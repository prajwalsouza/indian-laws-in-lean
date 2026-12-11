import Lean

namespace IndianConstitution.ReligionInEducation

/-
Source: official Constitution as on 10 September 2026, PDF p. 46 (printed p. 15).
Article 28 distinguishes providing religious instruction from requiring a person
to take part. Each output asks only whether this article's stated prohibition
applies. A negative answer is not permission under other law. Mixed or disputed
instruction is a classification question, not settled by the model.
See Aruna Roy (12 September 2002), official JUDIS PDF 18611, and
Anjum Kadari (5 November 2024), Supreme Court judgment, Part E.
-/

inductive Uncertainty where
  | evidenceGap (fact : String)
  | classificationOpen (issue : String)
  deriving DecidableEq, Repr

inductive Finding where
  | yes
  | no
  | unknown (reasons : List Uncertainty)
  deriving DecidableEq, Repr

def Finding.missing (fact : String) : Finding :=
  .unknown [.evidenceGap fact]

def Finding.reasons : Finding → List Uncertainty
  | .unknown reasons => reasons
  | _ => []

def Finding.negate : Finding → Finding
  | .yes => .no
  | .no => .yes
  | .unknown reasons => .unknown reasons

def Finding.both : Finding → Finding → Finding
  | .no, _ | _, .no => .no
  | .yes, answer | answer, .yes => answer
  | .unknown left, .unknown right => .unknown (left ++ right)

def Finding.either : Finding → Finding → Finding
  | .yes, _ | _, .yes => .yes
  | .no, answer | answer, .no => answer
  | .unknown left, .unknown right => .unknown (left ++ right)

def Finding.branch (condition whenYes whenNo : Finding) : Finding :=
  match condition with
  | .yes => whenYes
  | .no => whenNo
  | .unknown reasons =>
    match whenYes, whenNo with
    | .yes, .yes => .yes
    | .no, .no => .no
    | _, _ => .unknown (reasons ++ whenYes.reasons ++ whenNo.reasons)

-- Bounds are inclusive and use a common scale. Time ordinals order instants.
structure Bounds where
  lower : Nat
  upper : Nat
  ordered : lower ≤ upper

def Bounds.atMost (bounds : Bounds) (threshold : Nat) (fact : String) : Finding :=
  if bounds.upper ≤ threshold then .yes
  else if threshold < bounds.lower then .no
  else .missing fact

-- ART 28 | PDF 46 | Instruction and compulsory participation with funding, founding instrument, venue, minority, and consent supplied.
-- Clauses (1) and (2) use the institution's maintenance and administration
-- status when instruction is provided. Use units that preserve zero exactly for non-State maintenance. Do not infer
-- legal maintenance status from general budget figures. Times must preserve
-- the actual ordering; a shared calendar date need not establish consent by the requirement.

structure Institution28 where
  educational : Finding
  maintainedFromStateFunds : Finding
  nonStateMaintenance : Option Bounds
  administeredByState : Finding
  establishedUnderEndowmentOrTrust : Finding
  foundingInstrumentRequiresInstructionHere : Finding
  recognisedByState : Finding
  receivesStateAid : Finding

def Institution28.whollyStateMaintained (institution : Institution28) : Finding :=
  let noNonStateMaintenance :=
    match institution.nonStateMaintenance with
    | some amount => amount.atMost 0 "whether non-State maintenance exceeds zero"
    | none => Finding.missing "amount of non-State maintenance"
  institution.maintainedFromStateFunds.both noNonStateMaintenance

def Institution28.instructionException (institution : Institution28) : Finding :=
  (institution.administeredByState.both institution.establishedUnderEndowmentOrTrust).both
    institution.foundingInstrumentRequiresInstructionHere

-- Classification is supplied, not inferred from a course title. Mere academic
-- study of religion is not the religious instruction prohibited in clause (1).
inductive Instruction28 where
  | noneProvided
  | academicStudyOnly
  | religiousInstruction
  | classificationOpen

def Instruction28.isReligiousInstruction : Instruction28 → Finding
  | .noneProvided | .academicStudyOnly => .no
  | .religiousInstruction => .yes
  | .classificationOpen => .unknown [.classificationOpen "whether the teaching is religious instruction"]

def instructionProhibited28 (institution : Institution28)
    (instruction : Instruction28) : Finding :=
  (institution.educational.both instruction.isReligiousInstruction).both
    (institution.whollyStateMaintained.both institution.instructionException.negate)

-- Clause (3) uses recognition or aid at the time participation is required.
-- Minority is a legal input for that time. The consent record identifies the
-- relevant signer and whether the consent covers the specific participation.
-- A recorded act of consent must already have occurred at the assessment instant.

inductive Consent28 where
  | absent
  | undocumented
  | given (byRelevantSigner coversParticipation : Finding) (givenAt : Option Bounds)

def Consent28.establishedAt (instant : Nat) : Consent28 → Finding
  | .absent => .no
  | .undocumented => .missing "whether consent was given"
  | .given signer covers givenAt =>
    let timely :=
      match givenAt with
      | some time => time.atMost instant "consent timing relative to requirement"
      | none => Finding.missing "consent timing"
    (signer.both covers).both timely

inductive Participation28 where
  | religiousInstruction (inInstitution : Finding)
  | religiousWorship (inInstitution inAttachedPremises : Finding)
  | other

def Participation28.qualifies : Participation28 → Finding
  | .religiousInstruction inInstitution => inInstitution
  | .religiousWorship inInstitution attached => inInstitution.either attached
  | .other => .no

structure Requirement28 where
  personAttendsInstitution : Finding
  requiredToParticipate : Finding
  participation : Participation28
  minor : Finding
  personalConsent : Consent28
  guardianConsent : Consent28
  instant : Nat

def participationProhibited28 (institution : Institution28)
    (requirement : Requirement28) : Finding :=
  let coveredInstitution :=
    institution.educational.both
      (institution.recognisedByState.either institution.receivesStateAid)
  let coveredRequirement :=
    (requirement.personAttendsInstitution.both requirement.requiredToParticipate).both
      requirement.participation.qualifies
  let consent := requirement.minor.branch
    (requirement.guardianConsent.establishedAt requirement.instant)
    (requirement.personalConsent.establishedAt requirement.instant)
  (coveredInstitution.both coveredRequirement).both consent.negate

private def school28 : Institution28 where
  educational := .yes
  maintainedFromStateFunds := .yes
  nonStateMaintenance := some ⟨0, 0, by decide⟩
  administeredByState := .yes
  establishedUnderEndowmentOrTrust := .no
  foundingInstrumentRequiresInstructionHere := .no
  recognisedByState := .yes
  receivesStateAid := .no

example :
    instructionProhibited28 school28 .religiousInstruction = .yes ∧
    instructionProhibited28
      { school28 with nonStateMaintenance := some ⟨0, 1, by decide⟩ } .religiousInstruction =
      .missing "whether non-State maintenance exceeds zero" ∧
    instructionProhibited28
      { school28 with nonStateMaintenance := some ⟨1, 1, by decide⟩ } .religiousInstruction = .no ∧
    instructionProhibited28
      { school28 with establishedUnderEndowmentOrTrust := .yes,
                      foundingInstrumentRequiresInstructionHere := .yes } .religiousInstruction = .no :=
  by decide

private def worship28 : Requirement28 where
  personAttendsInstitution := .yes
  requiredToParticipate := .yes
  participation := .religiousWorship .no .yes
  minor := .yes
  personalConsent := .given .yes .yes (some ⟨6, 6, by decide⟩)
  guardianConsent := .absent
  instant := 7

example :
    participationProhibited28 school28 worship28 = .yes ∧
    participationProhibited28 school28 { worship28 with minor := .no } = .no ∧
    participationProhibited28 school28
      { worship28 with minor := .missing "minority status" } =
      .missing "minority status" ∧
    participationProhibited28 school28
      { worship28 with participation := .religiousInstruction .no } = .no := by decide

example :
    participationProhibited28 school28
      { worship28 with guardianConsent := .given .yes .yes (some ⟨7, 8, by decide⟩) } =
      .missing "consent timing relative to requirement" ∧
    participationProhibited28 school28
      { worship28 with guardianConsent := .given .yes .yes (some ⟨7, 7, by decide⟩) } =
      .no := by decide

example :
    instructionProhibited28 school28 .academicStudyOnly = .no ∧
    instructionProhibited28 school28 .classificationOpen =
      .unknown [.classificationOpen "whether the teaching is religious instruction"] ∧
    instructionProhibited28
      { school28 with administeredByState := .no, establishedUnderEndowmentOrTrust := .yes,
                      foundingInstrumentRequiresInstructionHere := .yes }
      .religiousInstruction = .yes := by decide

example :
    participationProhibited28
      { school28 with recognisedByState := .no, receivesStateAid := .yes,
                      nonStateMaintenance := some ⟨1, 1, by decide⟩ }
      worship28 = .yes ∧
    participationProhibited28 school28
      { worship28 with guardianConsent := .given .yes .yes (some ⟨8, 8, by decide⟩) } =
      .yes ∧
    participationProhibited28 school28
      { worship28 with guardianConsent := .given .yes .no (some ⟨6, 6, by decide⟩) } =
      .yes := by decide

example :
    participationProhibited28 school28 { worship28 with guardianConsent := .undocumented } =
      .missing "whether consent was given" ∧
    participationProhibited28
      { school28 with recognisedByState := .no, receivesStateAid := .no } worship28 =
      .no := by decide

end IndianConstitution.ReligionInEducation
