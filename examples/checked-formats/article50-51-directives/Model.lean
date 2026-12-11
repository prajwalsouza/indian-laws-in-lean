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

-- ART 50 | PDF 55 | Steps toward institutional separation in State public services; qualifying steps and review period are supplied
-- The evidence describes the same body of steps over the same period.
-- Sufficiency is an evaluative input. The supplied text gives no schedule,
-- measure, or required count of steps. A choice of means can be recorded
-- before there is evidence that the State took the steps.
-- History and judicial notes. The supplied page gives none for this article.

structure Evidence50 where
  stepsTaken : Fact := .unknown
  towardJudiciaryExecutiveSeparation : Fact := .unknown
  inStatePublicServices : Fact := .unknown
  qualifiesAsTakingSteps : Fact := .unknown
  deriving Repr

def assess50 (review : StateReview) (e : Evidence50) : DirectiveAssessment :=
  ⟨assess review.scope (Fact.all
    [e.stepsTaken, e.towardJudiciaryExecutiveSeparation,
      e.inStatePublicServices, e.qualifiesAsTakingSteps]), review.means⟩

example :
    let review : StateReview :=
      { stateActor := .yes
        provisionOperative := .yes
        means := .chosenByAuthority "service reorganisation" }
    let evidence : Evidence50 :=
      { stepsTaken := .yes
        towardJudiciaryExecutiveSeparation := .yes
        inStatePublicServices := .yes }
    (assess50 review evidence).status = .conductUnknown ∧
    (assess50 review { evidence with qualifiesAsTakingSteps := .yes }).status =
      .met ∧
    (assess50 review { evidence with stepsTaken := .no }).status = .unmet := by
  decide

-- ART 51 | PDF 55 | Four State endeavours; qualifying effort in the review period and evaluation of its object are supplied
-- Inputs concern endeavours toward each stated object during the review
-- period. They may refer to a common course of conduct. For (c) both
-- respect inputs concern dealings between organised peoples. The text
-- supplies no test for sufficient endeavours or compulsory means.
-- History and judicial notes. The supplied page gives none for this article.

structure Evidence51 where
  promoteInternationalPeace : Fact := .unknown
  promoteInternationalSecurity : Fact := .unknown
  maintainJustRelationsBetweenNations : Fact := .unknown
  maintainHonourableRelationsBetweenNations : Fact := .unknown
  fosterRespectForInternationalLawInDealings : Fact := .unknown
  fosterRespectForTreatyObligationsInDealings : Fact := .unknown
  encourageInternationalDisputeSettlementByArbitration : Fact := .unknown
  deriving Repr

structure Assessment51 where
  a : Assessment
  b : Assessment
  c : Assessment
  d : Assessment
  means : StateMeans
  deriving Repr

def assess51 (review : StateReview) (e : Evidence51) : Assessment51 :=
  let judge := assess review.scope
  { a := judge (e.promoteInternationalPeace.both e.promoteInternationalSecurity)
    b := judge (e.maintainJustRelationsBetweenNations.both
      e.maintainHonourableRelationsBetweenNations)
    c := judge (e.fosterRespectForInternationalLawInDealings.both
      e.fosterRespectForTreatyObligationsInDealings)
    d := judge e.encourageInternationalDisputeSettlementByArbitration
    means := review.means }

example :
    let review : StateReview := { stateActor := .yes, provisionOperative := .yes }
    let result := assess51 review
      { promoteInternationalPeace := .yes
        promoteInternationalSecurity := .yes
        maintainJustRelationsBetweenNations := .yes
        maintainHonourableRelationsBetweenNations := .no
        fosterRespectForInternationalLawInDealings := .yes
        encourageInternationalDisputeSettlementByArbitration := .yes }
    result.a = .met ∧ result.b = .unmet ∧ result.c = .conductUnknown ∧
      result.d = .met := by decide

end IndianConstitution.DirectivePrinciplesAndDuties
