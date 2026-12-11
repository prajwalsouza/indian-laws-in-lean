import Lean

namespace IndianConstitution.CitizenshipContinuation

/-!
Articles 10 and 11 only. Legislative Department edition, 10 September 2026,
PDF p. 36; Article 394, PDF p. 283. On the caller’s common time scale, the
commencement point is 26 January 1950. Unlike Articles 5–9, Articles 10 and
11 are not specified to come into force at once under Article 394.

These checks do not determine whether a law is valid or decide anyone’s
present citizenship.
-/

inductive Evidence where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

namespace Evidence

def conj : Evidence → Evidence → Evidence
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def all (facts : List Evidence) : Evidence :=
  facts.foldr conj .yes

end Evidence

-- All dates share a caller-supplied time scale. Both bounds are inclusive.
-- An absent interval means the available evidence supplies no usable bounds.
structure Bounds where
  earliest : Nat
  latest : Nat
  ordered : earliest ≤ latest

def Bounds.point (time : Nat) : Bounds :=
  ⟨time, time, Nat.le_refl time⟩

def noLaterThan : Option Bounds → Option Bounds → Evidence
  | some eventTime, some deadline =>
      if eventTime.latest ≤ deadline.earliest then .yes
      else if deadline.latest < eventTime.earliest then .no
      else .unknown
  | _, _ => .unknown

structure Clock where
  commencement : Nat
  assessedAt : Nat

def Clock.inForce (clock : Clock) : Evidence :=
  if clock.commencement ≤ clock.assessedAt then .yes else .no

def Clock.byAssessment (clock : Clock) (eventTime : Option Bounds) : Evidence :=
  noLaterThan eventTime (some (Bounds.point clock.assessedAt))

inductive Lawmaker where
  | parliament
  | another
  | unverified
  deriving DecidableEq, Repr

def Lawmaker.isParliament : Lawmaker → Evidence
  | .parliament => .yes
  | .another => .no
  | .unverified => .unknown

-- ART 10 | PDF 36 | Continuation of existing Part II citizenship, subject to the supplied effect of applicable parliamentary law

namespace Article10

structure Title where
  -- Covers both citizenship and deemed citizenship under the foregoing provisions.
  underForegoingProvisions : Evidence := .unknown
  heldFrom : Option Bounds := none

inductive DelegatedDecision where
  | retains
  | ends
  | pending
  | unverified
  deriving DecidableEq, Repr

inductive LegalEffect where
  | retains
  | ends
  | unresolved
  | delegated (decision : DelegatedDecision)
  deriving DecidableEq, Repr

structure Provision where
  lawmaker : Lawmaker := .unverified
  enactedAsLaw : Evidence := .unknown
  applicableToClaimant : Evidence := .unknown
  effectTime : Option Bounds := none
  effect : LegalEffect := .unresolved

inductive LawRecord where
  | noApplicableRestriction
  | incomplete
  | candidate (provision : Provision)

inductive Continuation where
  | continues
  | doesNotContinue
  | evidenceGap
  | authorityDecisionPending
  deriving DecidableEq, Repr

def LegalEffect.result : LegalEffect → Continuation
  | .retains | .delegated .retains => .continues
  | .ends | .delegated .ends => .doesNotContinue
  | .delegated .pending => .authorityDecisionPending
  | .unresolved | .delegated .unverified => .evidenceGap

-- The candidate represents the net effect of the relevant provisions through
-- assessment, with applicability and timing supplied after accounting for any
-- transitional terms. Pending means the governing law leaves a decision to an
-- authority and that decision is outstanding. Unverified means its status is
-- missing from the record.
def LawRecord.effectAt (record : LawRecord) (clock : Clock) : Continuation :=
  match record with
  | .noApplicableRestriction => .continues
  | .incomplete => .evidenceGap
  | .candidate provision =>
      let governs := Evidence.all
        [provision.lawmaker.isParliament, provision.enactedAsLaw,
         provision.applicableToClaimant, clock.byAssessment provision.effectTime]
      match governs, provision.effect.result with
      | .no, _ => .continues
      | .yes, answer => answer
      | .unknown, .continues => .continues
      | .unknown, _ => .evidenceGap

-- Continuation requires a title already held by assessment. The result concerns
-- continuation of that Part II citizenship.
def continuation (clock : Clock) (title : Title) (law : LawRecord) : Continuation :=
  let held := Evidence.all
    [clock.inForce, title.underForegoingProvisions, clock.byAssessment title.heldFrom]
  match held, law.effectAt clock with
  | .no, _ | _, .doesNotContinue => .doesNotContinue
  | .yes, answer => answer
  | .unknown, _ => .evidenceGap

private def existingTitle : Title := ⟨.yes, some (Bounds.point 10)⟩

private def terminatingLaw : Provision :=
  ⟨.parliament, .yes, .yes, some ⟨12, 13, by decide⟩, .ends⟩

example :
    continuation ⟨10, 11⟩ existingTitle (.candidate terminatingLaw) = .continues := by decide

example :
    continuation ⟨10, 12⟩ existingTitle (.candidate terminatingLaw) = .evidenceGap := by decide

example :
    continuation ⟨10, 13⟩ existingTitle (.candidate terminatingLaw) =
      .doesNotContinue := by decide

example :
    continuation ⟨10, 13⟩ existingTitle
      (.candidate { terminatingLaw with lawmaker := .another }) = .continues := by decide

example :
    continuation ⟨10, 13⟩ existingTitle
      (.candidate { terminatingLaw with effect := .delegated .pending })
      = .authorityDecisionPending := by decide

example :
    continuation ⟨10, 13⟩ existingTitle
      (.candidate { terminatingLaw with effect := .delegated .unverified })
      = .evidenceGap := by decide

example :
    continuation ⟨10, 10⟩ {} .noApplicableRestriction = .evidenceGap := by decide

example : continuation ⟨10, 13⟩ existingTitle .incomplete = .evidenceGap ∧
    continuation ⟨10, 13⟩ existingTitle .noApplicableRestriction = .continues := by decide

end Article10

-- ART 11 | PDF 36 | Preservation of Parliament's lawmaking power, with the measure's legal form and subject supplied externally

namespace Article11

inductive Subject where
  | acquisition
  | termination
  | otherCitizenshipMatter
  | unrelated
  | unverified
  deriving DecidableEq, Repr

def Subject.concernsCitizenship : Subject → Evidence
  | .acquisition | .termination | .otherCitizenshipMatter => .yes
  | .unrelated => .no
  | .unverified => .unknown

structure Measure where
  lawmaker : Lawmaker := .unverified
  byLaw : Evidence := .unknown
  subject : Subject := .unverified

-- A yes means the foregoing provisions preserve Parliament's power to make
-- this provision by law. A proposed measure can be assessed on its intended
-- legal form. The result is limited to the effect of the foregoing provisions
-- on that power.
def powerPreserved (clock : Clock) (measure : Measure) : Evidence :=
  Evidence.all [clock.inForce, measure.lawmaker.isParliament, measure.byLaw,
    measure.subject.concernsCitizenship]

example :
    powerPreserved ⟨10, 10⟩ ⟨.parliament, .yes, .acquisition⟩ = .yes ∧
    powerPreserved ⟨10, 10⟩ ⟨.parliament, .yes, .termination⟩ = .yes ∧
    powerPreserved ⟨10, 10⟩ ⟨.parliament, .yes, .otherCitizenshipMatter⟩ = .yes := by decide

example :
    powerPreserved ⟨10, 10⟩ ⟨.parliament, .yes, .unverified⟩ = .unknown ∧
    powerPreserved ⟨10, 10⟩ ⟨.parliament, .yes, .unrelated⟩ = .no ∧
    powerPreserved ⟨10, 10⟩ ⟨.another, .yes, .termination⟩ = .no ∧
    powerPreserved ⟨10, 10⟩ ⟨.parliament, .no, .acquisition⟩ = .no ∧
    powerPreserved ⟨10, 9⟩ ⟨.parliament, .yes, .acquisition⟩ = .no := by decide

end Article11

end IndianConstitution.CitizenshipContinuation
