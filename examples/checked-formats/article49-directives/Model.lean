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

-- ART 49 | PDF 55 | State protection by asset and threat; qualifying declaration, threat relevance and protective adequacy are supplied
-- History. The footnote gives 1 November 1956 as the effective date of
-- the substitution. The earlier formula required declaration by Parliament
-- by law. The substituted formula also admits declaration under its law.
-- Judicial notes. The supplied page contains no judicial annotation.

inductive AssetKind49 where
  | monument
  | place
  | object
  | other
  deriving DecidableEq, Repr

inductive Threat49 where
  | spoliation
  | disfigurement
  | destruction
  | removal
  | disposal
  | export
  deriving DecidableEq, Repr

structure Declaration49 where
  directByParliamentaryLaw : Fact := .unknown
  underParliamentaryLaw : Fact := .unknown
  deriving Repr

-- Each declaration input concerns national importance and legal effect on
-- the assessment date. The source supplies neither the declaring instrument
-- nor the criteria for artistic or historic interest.
def declarationApplies49 (asOf : Option Bounds) (d : Declaration49) : Fact :=
  d.directByParliamentaryLaw.either
    ((effectiveFrom 19561101 asOf).both d.underParliamentaryLaw)

structure Evidence49 where
  kind : Option AssetKind49 := none
  artisticInterest : Fact := .unknown
  historicInterest : Fact := .unknown
  declaration : Declaration49 := {}
  threatApplies : Threat49 → Fact := fun _ => .unknown
  protectedAgainst : Threat49 → Fact := fun _ => .unknown

def eligibleKind49 : Option AssetKind49 → Fact
  | some .monument | some .place | some .object => .yes
  | some .other => .no
  | none => .unknown

-- Evaluate each of the six specified threats using its own applicability
-- and protection evidence. A known irrelevant threat falls outside scope.
-- This is a Part IV direction, not a stand-alone judicial remedy.
def assess49 (review : StateReview) (asOf : Option Bounds)
    (e : Evidence49) (threat : Threat49) : DirectiveAssessment :=
  let scope := Fact.all
    [review.scope, eligibleKind49 e.kind,
      e.artisticInterest.either e.historicInterest,
      declarationApplies49 asOf e.declaration, e.threatApplies threat]
  ⟨assess scope (e.protectedAgainst threat), review.means⟩

example :
    let delegated : Declaration49 := ⟨.no, .yes⟩
    declarationApplies49 (some (Bounds.exact 19561031)) delegated = .no ∧
    declarationApplies49 (some (Bounds.exact 19561101)) delegated = .yes ∧
    declarationApplies49 (some ⟨19561031, 19561101, by decide⟩) delegated =
      .unknown := by decide

example :
    let evidence : Evidence49 :=
      { kind := some .object
        historicInterest := .yes
        declaration := { directByParliamentaryLaw := .yes }
        threatApplies := fun threat => Fact.fromBool (decide (threat = .export))
        protectedAgainst := fun _ => .no }
    (assess49 { stateActor := .yes, provisionOperative := .yes }
      none evidence .export).status = .unmet ∧
    (assess49 { stateActor := .yes, provisionOperative := .yes }
      none evidence .removal).status = .outOfScope := by decide

end IndianConstitution.DirectivePrinciplesAndDuties
