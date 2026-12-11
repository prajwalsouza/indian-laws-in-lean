import Lean

/-!
Constitution of India, Legislative Department edition as on 10 September 2026,
PDF p. 37 (printed p. 6). Article 12 identifies which bodies can count as the
State in Part III; Article 14 protects any person under two equality guarantees.

This is a textual model. It takes the facts and applicable legal findings as
inputs and does not decide the facts, equality doctrine or any real case.
-/

namespace IndianConstitution.StateAndEquality

inductive Uncertainty where
  | evidence
  | authority
  | both
  deriving DecidableEq, Repr

def Uncertainty.merge (a b : Uncertainty) : Uncertainty :=
  if a = b then a else .both

-- An authority uncertainty represents a determination left open by an applicable
-- standard supplied by the caller. These articles confer no general discretion
-- to dispense with their thresholds.
inductive Finding where
  | yes
  | no
  | unknown (reason : Uncertainty)
  deriving DecidableEq, Repr

def Finding.neg : Finding → Finding
  | .yes => .no
  | .no => .yes
  | .unknown reason => .unknown reason

def Finding.conj : Finding → Finding → Finding
  | .no, _ => .no
  | _, .no => .no
  | .yes, b => b
  | a, .yes => a
  | .unknown a, .unknown b => .unknown (a.merge b)

def Finding.disj (a b : Finding) : Finding :=
  (a.neg.conj b.neg).neg

def Finding.choose (condition whenYes whenNo : Finding) : Finding :=
  match condition with
  | .yes => whenYes
  | .no => whenNo
  | .unknown reason =>
    match whenYes, whenNo with
    | .yes, .yes => .yes
    | .no, .no => .no
    | .unknown a, .unknown b => .unknown ((reason.merge a).merge b)
    | .unknown a, _ => .unknown (reason.merge a)
    | _, .unknown b => .unknown (reason.merge b)
    | _, _ => .unknown reason

inductive DefinitionContext where
  | ordinary
  | otherwiseRequired (classification : Finding)
  | unresolved (reason : Uncertainty) (classificationIfRequired : Finding)
  deriving Repr

def DefinitionContext.resolve (context : DefinitionContext) (ordinary : Finding) : Finding :=
  match context with
  | .ordinary => ordinary
  | .otherwiseRequired classification => classification
  | .unresolved reason classification =>
    Finding.choose (.unknown reason) classification ordinary

-- ART 12 | PDF 37 | Part III State classification; context, authority status, territory and Union control depend on supplied facts
inductive EntityKind where
  | governmentOfIndia
  | parliamentOfIndia
  | stateGovernment
  | stateLegislature
  | localAuthority
  | otherAuthority
  | otherEntity
  deriving Repr

structure StateInput where
  context : DefinitionContext
  kind : Option EntityKind := none
  withinIndia : Finding := .unknown .evidence
  underGovernmentOfIndiaControl : Finding := .unknown .evidence
  additionalInclusion : Finding := .unknown .evidence

-- A supplied kind identifies an established institutional category. The
-- territorial and control routes apply to local and other authorities.
-- Additional inclusion represents any independently established basis under
-- the ordinary inclusive definition. .no on all routes is appropriate only
-- where the exclusions have been established. "Authority" and constitutional
-- control are legal classifications, not facts inferred from registration,
-- funding or ordinary regulation. See Civil Appeal 14369/2015 (6 Nov 2026),
-- paragraphs 8–10. Neither that test nor contextual exceptions are automated.
def article12 (input : StateInput) : Finding :=
  let listed :=
    match input.kind with
    | some .governmentOfIndia => Finding.yes
    | some .parliamentOfIndia => .yes
    | some .stateGovernment => .yes
    | some .stateLegislature => .yes
    | some .localAuthority => input.withinIndia.disj input.underGovernmentOfIndiaControl
    | some .otherAuthority => input.withinIndia.disj input.underGovernmentOfIndiaControl
    | some .otherEntity => .no
    | none => .unknown .evidence
  input.context.resolve (listed.disj input.additionalInclusion)

private def art12Authority : StateInput :=
  { context := .ordinary
    kind := some .otherAuthority
    withinIndia := .no
    additionalInclusion := .no }

example : article12 art12Authority = .unknown .evidence := by decide
example : article12 { art12Authority with underGovernmentOfIndiaControl := .yes } =
    .yes := by decide
example : article12 { art12Authority with underGovernmentOfIndiaControl := .no } =
    .no := by decide
example : article12 { context := .ordinary, kind := some .parliamentOfIndia } =
    .yes := by decide
example : article12
    { context := .otherwiseRequired .no, kind := some .parliamentOfIndia } =
    .no := by decide

-- An unresolved contextual exception does not decide which classification wins.
example : article12
    { context := .unresolved .authority .no, kind := some .governmentOfIndia } =
    .unknown .authority := by decide

-- A legally classified local authority within India need not also establish Union control.
example : article12
    { context := .ordinary, kind := some .localAuthority, withinIndia := .yes } =
    .yes := by decide

-- A potential independent basis is not automatically rejected because the
-- ordinary institutional routes were ruled out.
example : article12
    { context := .ordinary, kind := some .otherEntity, additionalInclusion := .unknown .authority } =
    .unknown .authority := by decide

-- ART 14 | PDF 37 | Both equality guarantees for any person in India; State status, territorial nexus and substantive denial depend on supplied findings
structure Article14Input where
  actorIsState : Finding
  claimantIsPerson : Finding
  guaranteesAtIssueWithinIndia : Finding
  deniesEqualityBeforeLaw : Finding
  deniesEqualProtectionOfLaws : Finding

structure Article14Effects where
  equalityBeforeLawViolation : Finding
  equalProtectionViolation : Finding
  deriving DecidableEq, Repr

def Article14Effects.violation (effects : Article14Effects) : Finding :=
  effects.equalityBeforeLawViolation.disj effects.equalProtectionViolation

-- actorIsState can come from article12. The person threshold has no citizenship
-- condition. Denial under either guarantee suffices. The source supplies no
-- substantive criteria for finding either denial in a particular case.
def article14 (input : Article14Input) : Article14Effects :=
  let covered :=
    (input.actorIsState.conj input.claimantIsPerson).conj input.guaranteesAtIssueWithinIndia
  { equalityBeforeLawViolation := covered.conj input.deniesEqualityBeforeLaw
    equalProtectionViolation := covered.conj input.deniesEqualProtectionOfLaws }

private def art14Claim : Article14Input :=
  { actorIsState := .yes
    claimantIsPerson := .yes
    guaranteesAtIssueWithinIndia := .yes
    deniesEqualityBeforeLaw := .no
    deniesEqualProtectionOfLaws := .yes }

example : article14 art14Claim =
    { equalityBeforeLawViolation := .no, equalProtectionViolation := .yes } := by decide
example : (article14
    { art14Claim with deniesEqualityBeforeLaw := .yes, deniesEqualProtectionOfLaws := .no }
    ).violation = .yes := by decide
example : (article14 { art14Claim with guaranteesAtIssueWithinIndia := .no }).violation =
    .no := by decide
example : (article14
    { art14Claim with guaranteesAtIssueWithinIndia := .unknown .evidence }
    ).violation = .unknown .evidence := by decide
example : (article14
    { art14Claim with deniesEqualProtectionOfLaws := .unknown .authority }
    ).violation = .unknown .authority := by decide
example : (article14
    { art14Claim with
      claimantIsPerson := .unknown .evidence
      deniesEqualProtectionOfLaws := .unknown .authority }
    ).violation = .unknown .both := by decide

-- Neither the confirmed denial nor the location settles an open Article 12
-- control question. The combined result remains open.
example : (article14 { art14Claim with actorIsState := article12 art12Authority }).violation =
    .unknown .evidence := by decide

end IndianConstitution.StateAndEquality
