import Lean

namespace IndianConstitution.DirectivePrinciplesAndDuties

-- Facts are supplied for the assessment date or period. Unknown records an
-- unresolved factual or evaluative input. Conjunction and disjunction retain
-- a decisive known input even when another input is unknown.
inductive Fact where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

namespace Fact

def fromBool (b : Bool) : Fact := if b then .yes else .no

def both : Fact → Fact → Fact
  | .no, _ | _, .no => .no
  | .yes, b => b
  | a, .yes => a
  | .unknown, .unknown => .unknown

def either : Fact → Fact → Fact
  | .yes, _ | _, .yes => .yes
  | .no, b => b
  | a, .no => a
  | .unknown, .unknown => .unknown

def all (facts : List Fact) : Fact := facts.foldr both .yes

end Fact

structure Bounds where
  lo : Nat
  hi : Nat
  ordered : lo ≤ hi
  deriving Repr

namespace Bounds

def exact (n : Nat) : Bounds := ⟨n, n, Nat.le_refl n⟩

-- Both intervals are inclusive. Partial overlap leaves the answer unknown.
def inside (observed : Bounds) (allowed : Bounds) : Fact :=
  if allowed.lo ≤ observed.lo ∧ observed.hi ≤ allowed.hi then .yes
  else if observed.hi < allowed.lo ∨ allowed.hi < observed.lo then .no
  else .unknown

end Bounds

-- Date bounds encode valid civil dates as YYYYMMDD, supplied by the caller.
-- The effective date itself is included. None means the date is unavailable.
def effectiveFrom (cutoff : Nat) (asOf : Option Bounds) : Fact :=
  match asOf with
  | none => .unknown
  | some dates =>
      if cutoff ≤ dates.lo then .yes
      else if dates.hi < cutoff then .no
      else .unknown

inductive Assessment where
  | outOfScope
  | scopeUnknown
  | met
  | unmet
  | conductUnknown
  deriving DecidableEq, Repr

def assess (scope conduct : Fact) : Assessment :=
  match scope, conduct with
  | .no, _ => .outOfScope
  | .unknown, _ => .scopeUnknown
  | .yes, .yes => .met
  | .yes, .no => .unmet
  | .yes, .unknown => .conductUnknown

structure Readings (Reading Result : Type) where
  alternatives : List (Reading × Result)
  deriving Repr

-- Alternative textual scenarios are not court holdings. Count a definite
-- disagreement only when two resolved results differ. Unknown facts may
-- require further evidence but do not by themselves establish disagreement.
def Assessment.resolved : Assessment → Bool
  | .scopeUnknown | .conductUnknown => false
  | _ => true

def Readings.definiteDivergence {Reading Result : Type} [DecidableEq Result]
    (report : Readings Reading Result) (resolved : Result → Bool) : Bool :=
  match report.alternatives.filter (fun row => resolved row.2) with
  | [] => false
  | first :: rest =>
      rest.any (fun alternative => decide (alternative.2 ≠ first.2))

-- State implementation choices are recorded separately from evidence of
-- performance. A supplied choice describes the authority's selected means.
inductive StateMeans where
  | leftOpen
  | chosenByAuthority (description : String)
  deriving DecidableEq, Repr

structure StateReview where
  stateActor : Fact
  provisionOperative : Fact
  means : StateMeans := .leftOpen
  deriving Repr

def StateReview.scope (review : StateReview) : Fact :=
  review.stateActor.both review.provisionOperative

structure DirectiveAssessment where
  status : Assessment
  means : StateMeans
  deriving DecidableEq, Repr

-- ART 51A | PDF 56 | Scoped citizen duties (a), (g), (h), (k); citizenship, qualifying conduct, family status and age are supplied
-- History. The first footnote makes the insertion of Part IVA effective
-- on 3 January 1977. The second makes clause (k) effective on 1 April 2010.
-- Judicial notes. The supplied page contains no judicial annotation.

structure CitizenReview where
  asOf : Option Bounds := none
  citizenOfIndia : Fact := .unknown
  deriving Repr

def CitizenReview.scope (review : CitizenReview) : Fact :=
  review.citizenOfIndia.both (effectiveFrom 19770103 review.asOf)

-- Age bands distinguish the exact anniversary of a completed year from
-- the period after it and before the next anniversary. The caller supplies
-- age evidence under the applicable age reckoning, with inclusive bounds
-- when the evidence spans several bands.
def ageBand (completedYears : Nat) (exactAnniversary : Bool) : Nat :=
  2 * completedYears + (if exactAnniversary then 0 else 1)

inductive AgeReading51A where
  | strictlyBetweenAnniversaries
  | fromSixUntilFourteen
  | throughFourteenthAnniversary
  | throughCompletedAgeFourteen
  deriving DecidableEq, Repr

def AgeReading51A.window : AgeReading51A → Bounds
  | .strictlyBetweenAnniversaries =>
      ⟨ageBand 6 false, ageBand 13 false, by decide⟩
  | .fromSixUntilFourteen =>
      ⟨ageBand 6 true, ageBand 13 false, by decide⟩
  | .throughFourteenthAnniversary =>
      ⟨ageBand 6 true, ageBand 14 true, by decide⟩
  | .throughCompletedAgeFourteen =>
      ⟨ageBand 6 true, ageBand 14 false, by decide⟩

structure Evidence51AK where
  parentOfChild : Fact := .unknown
  guardianOfWard : Fact := .unknown
  age : Option Bounds := none
  providedEducationOpportunities : Fact := .unknown
  deriving Repr

-- Both relationship facts refer to the same assessed child or ward.
-- Model candidate readings of the endpoints rather than settling legal
-- age reckoning from the excerpt. The conduct input concerns opportunities
-- provided to that child or ward.
def assess51AK (review : CitizenReview) (e : Evidence51AK) :
    Readings AgeReading51A Assessment :=
  let base := Fact.all [review.scope, effectiveFrom 20100401 review.asOf,
    e.parentOfChild.either e.guardianOfWard]
  let readings : List AgeReading51A :=
    [.strictlyBetweenAnniversaries, .fromSixUntilFourteen,
      .throughFourteenthAnniversary, .throughCompletedAgeFourteen]
  ⟨readings.map (fun reading =>
    let ageQualifies := match e.age with
      | none => Fact.unknown
      | some observed => observed.inside reading.window
    (reading, assess (base.both ageQualifies) e.providedEducationOpportunities))⟩

inductive Environment51A where
  | naturalEnvironment
  | forests
  | lakes
  | rivers
  | wildlife
  deriving DecidableEq, Repr

structure Evidence51A where
  abideByConstitution : Fact := .unknown
  respectConstitutionalIdeals : Fact := .unknown
  respectConstitutionalInstitutions : Fact := .unknown
  respectNationalFlag : Fact := .unknown
  respectNationalAnthem : Fact := .unknown
  protectEnvironment : Environment51A → Fact := fun _ => .unknown
  improveEnvironment : Environment51A → Fact := fun _ => .unknown
  compassionForLivingCreatures : Fact := .unknown
  developScientificTemper : Fact := .unknown
  developHumanism : Fact := .unknown
  developSpiritOfInquiry : Fact := .unknown
  developSpiritOfReform : Fact := .unknown
  education : Evidence51AK := {}

def environmentalConduct51A (e : Evidence51A) (domain : Environment51A) : Fact :=
  (e.protectEnvironment domain).both (e.improveEnvironment domain)

structure Assessment51A where
  a : Assessment
  g : Assessment
  h : Assessment
  k : Readings AgeReading51A Assessment
  deriving Repr

def assess51A (review : CitizenReview) (e : Evidence51A) : Assessment51A :=
  let judge := fun facts => assess review.scope (Fact.all facts)
  { a := judge [e.abideByConstitution, e.respectConstitutionalIdeals,
      e.respectConstitutionalInstitutions, e.respectNationalFlag,
      e.respectNationalAnthem]
    g := judge [environmentalConduct51A e .naturalEnvironment,
      environmentalConduct51A e .forests, environmentalConduct51A e .lakes,
      environmentalConduct51A e .rivers, environmentalConduct51A e .wildlife,
      e.compassionForLivingCreatures]
    h := judge [e.developScientificTemper, e.developHumanism,
      e.developSpiritOfInquiry, e.developSpiritOfReform]
    k := assess51AK review e.education }

example :
    let review : CitizenReview :=
      { asOf := some (Bounds.exact 20100401), citizenOfIndia := .yes }
    let education : Evidence51AK :=
      { parentOfChild := .yes
        age := some (Bounds.exact (ageBand 14 true))
        providedEducationOpportunities := .no }
    (assess51AK review education).alternatives =
      [(.strictlyBetweenAnniversaries, .outOfScope),
        (.fromSixUntilFourteen, .outOfScope),
        (.throughFourteenthAnniversary, .unmet),
        (.throughCompletedAgeFourteen, .unmet)] ∧
    (assess51AK review education).definiteDivergence Assessment.resolved = true ∧
    (assess51AK review
      { education with age := some ⟨ageBand 13 false, ageBand 14 true, by decide⟩ }
      ).alternatives =
      [(.strictlyBetweenAnniversaries, .scopeUnknown),
        (.fromSixUntilFourteen, .scopeUnknown),
        (.throughFourteenthAnniversary, .unmet),
        (.throughCompletedAgeFourteen, .unmet)] ∧
    (assess51AK { review with asOf := some (Bounds.exact 20100331) }
      education).alternatives.all (fun outcome => decide (outcome.2 = .outOfScope)) =
      true ∧
    (assess51AK review { education with parentOfChild := .no, guardianOfWard := .no }
      ).alternatives.all (fun outcome => decide (outcome.2 = .outOfScope)) =
      true := by decide

-- Evidence on the overall environment does not silently settle named
-- domains, and an unresolved reading does not masquerade as opposition.
example :
    let review : CitizenReview :=
      { asOf := some (Bounds.exact 20100401), citizenOfIndia := .yes }
    let evidence : Evidence51A :=
      { protectEnvironment := fun _ => .yes
        improveEnvironment := fun domain =>
          if domain = .rivers then .unknown else .yes
        compassionForLivingCreatures := .yes }
    (assess51A review evidence).g = .conductUnknown ∧
    (assess51A review
      { evidence with improveEnvironment := fun domain =>
        if domain = .rivers then .no else .yes }).g = .unmet ∧
    (assess51A review
      { evidence with improveEnvironment := fun _ => .yes }).g = .met := by decide

example :
    let report : Readings AgeReading51A Assessment :=
      ⟨[(.fromSixUntilFourteen, .scopeUnknown), (.throughFourteenthAnniversary, .met)]⟩
    report.definiteDivergence Assessment.resolved = false := by decide

end IndianConstitution.DirectivePrinciplesAndDuties
