import Lean

namespace IndianConstitution.MinorityCulturalEducationalRights

inductive Uncertainty where
  | evidenceGap
  | authorityPending
  | both
  deriving DecidableEq, Repr

def Uncertainty.merge : Uncertainty → Uncertainty → Uncertainty
  | .evidenceGap, .evidenceGap => .evidenceGap
  | .authorityPending, .authorityPending => .authorityPending
  | _, _ => .both

-- An authority may still need to make an evaluative finding even when facts
-- are available. AuthorityPending confers no power to waive a constitutional duty.
inductive Finding where
  | yes
  | no
  | unknown (cause : Uncertainty)
  deriving DecidableEq, Repr

def Finding.negate : Finding → Finding
  | .yes => .no
  | .no => .yes
  | .unknown cause => .unknown cause

def Finding.andAlso : Finding → Finding → Finding
  | .no, _ => .no
  | _, .no => .no
  | .yes, other => other
  | other, .yes => other
  | .unknown a, .unknown b => .unknown (a.merge b)

def Finding.orElse (a b : Finding) : Finding :=
  (a.negate.andAlso b.negate).negate

def Finding.all (facts : List Finding) : Finding :=
  facts.foldr Finding.andAlso .yes

def Finding.any (facts : List Finding) : Finding :=
  facts.foldr Finding.orElse .no

structure Alternatives (Reading : Type) where
  firstReading : Reading
  firstResult : Finding
  secondReading : Reading
  secondResult : Finding
  deriving Repr

def compareReadings (first second : Reading) (rule : Reading → Finding) :
    Alternatives Reading :=
  ⟨first, rule first, second, rule second⟩

inductive ReadingStatus where
  | agreedYes
  | agreedNo
  | disputed
  | unresolved
  deriving DecidableEq, Repr

def Alternatives.status (results : Alternatives Reading) : ReadingStatus :=
  match results.firstResult, results.secondResult with
  | .yes, .yes => .agreedYes
  | .no, .no => .agreedNo
  | .yes, .no => .disputed
  | .no, .yes => .disputed
  | _, _ => .unresolved

structure NatBounds where
  lower : Nat
  upper : Nat
  ordered : lower ≤ upper

def NatBounds.exact (n : Nat) : NatBounds :=
  ⟨n, n, Nat.le_refl n⟩

-- Inclusive bounds. Overlap alone cannot settle the comparison, and the bounds
-- alone supply no evidence about dependence between the two quantities.
def NatBounds.atLeast (quantity minimum : NatBounds) : Finding :=
  if minimum.upper ≤ quantity.lower then .yes
  else if quantity.upper < minimum.lower then .no
  else .unknown .evidenceGap

-- ART 29 | PDF 46 | Conservation and admissions in the snapshot; distinctness and the effect of mixed admission grounds require findings.
-- Operative cl. (1). The claim concerns conservation of the selected feature.
-- Distinctness and whether the feature is the group's own are supplied findings.
inductive CulturalFeature where
  | language
  | script
  | culture
  deriving DecidableEq, Repr

structure ConservationClaim where
  sectionOfCitizens : Finding
  residesInIndia : Finding
  distinctLanguageOfItsOwn : Finding
  distinctScriptOfItsOwn : Finding
  distinctCultureOfItsOwn : Finding

def conservationRight29_1 (claim : ConservationClaim) (feature : CulturalFeature) :
    Finding :=
  let distinctAndOwn := match feature with
    | .language => claim.distinctLanguageOfItsOwn
    | .script => claim.distinctScriptOfItsOwn
    | .culture => claim.distinctCultureOfItsOwn
  Finding.all [claim.sectionOfCitizens, claim.residesInIndia, distinctAndOwn]

-- Operative cl. (2). The findings on grounds concern reasons for the actual
-- denial. Each listed ground is tracked so that any combination can qualify.
inductive OtherAdmissionGrounds where
  | none
  | operative (independentlySufficient : Finding)
  | unknown (cause : Uncertainty)

structure AdmissionCase where
  citizen : Finding
  educationalInstitution : Finding
  stateMaintained : Finding
  stateFundedAid : Finding
  admissionDenied : Finding
  religion : Finding
  race : Finding
  caste : Finding
  language : Finding
  otherGrounds : OtherAdmissionGrounds

-- Candidate readings of "only" differ on whether an operative unlisted
-- ground defeats the claim when that ground could not itself justify denial.
inductive AdmissionReading where
  | anyOtherOperativeGround
  | independentlySufficientOtherGround
  deriving DecidableEq, Repr

def admissionViolation29_2 (c : AdmissionCase) (reading : AdmissionReading) :
    Finding :=
  let otherGround : Finding := match c.otherGrounds with
    | .none => .no
    | .unknown cause => .unknown cause
    | .operative sufficient =>
      match reading with
      | .anyOtherOperativeGround => .yes
      | .independentlySufficientOtherGround => sufficient
  Finding.all [
    c.citizen, c.educationalInstitution,
    c.stateMaintained.orElse c.stateFundedAid, c.admissionDenied,
    Finding.any [c.religion, c.race, c.caste, c.language], otherGround.negate
  ]

def admissionReadings29_2 (c : AdmissionCase) : Alternatives AdmissionReading :=
  compareReadings .anyOtherOperativeGround .independentlySufficientOtherGround
    (admissionViolation29_2 c)

-- Judicial notes and amendment history for Article 29 are absent from this extract.

private def admission29 : AdmissionCase :=
  ⟨.yes, .yes, .no, .yes, .yes, .no, .no, .yes, .no, .none⟩

example :
    conservationRight29_1 ⟨.yes, .yes, .no, .yes, .no⟩ .script = .yes ∧
    conservationRight29_1 ⟨.yes, .yes, .no, .yes, .no⟩ .language = .no := by decide

example :
    (admissionReadings29_2 admission29).status = .agreedYes ∧
    (admissionReadings29_2 { admission29 with stateFundedAid := .no }).status =
      .agreedNo ∧
    (admissionReadings29_2 { admission29 with otherGrounds := .operative .yes }).status =
      .agreedNo := by decide

example :
    (admissionReadings29_2 { admission29 with otherGrounds := .operative .no }).status =
      .disputed ∧
    (admissionReadings29_2
      { admission29 with otherGrounds := .operative (.unknown .evidenceGap) }).status =
      .unresolved := by decide

-- ART 30 | PDF 46-47 | Establishment, administration, acquisition and aid; minority reference unit and acquisition impact require findings.
-- Operative cl. (1). The excerpt supplies religion and language as bases.
-- India-wide and State or Union territory are candidate reference units.
-- Each input is a finding for the relevant group and unit. The excerpt
-- supplies neither a population cutoff nor a rule selecting the unit.
inductive MinorityUnit where
  | india
  | stateOrUnionTerritory
  deriving DecidableEq, Repr

structure MinorityBases where
  religious : Finding
  linguistic : Finding

structure MinorityFindings where
  india : MinorityBases
  stateOrUnionTerritory : MinorityBases

def MinorityFindings.qualifies (facts : MinorityFindings) (unit : MinorityUnit) :
    Finding :=
  let bases := match unit with
    | .india => facts.india
    | .stateOrUnionTerritory => facts.stateOrUnionTerritory
  bases.religious.orElse bases.linguistic

inductive EducationalAct where
  | establish
  | administer
  deriving DecidableEq, Repr

structure EducationalClaim where
  minority : MinorityFindings
  educationalInstitution : Finding
  establishmentOfChoice : Finding
  administrationOfChoice : Finding

def educationalRight30_1 (c : EducationalClaim) (act : EducationalAct)
    (unit : MinorityUnit) : Finding :=
  let exerciseOfChoice := match act with
    | .establish => c.establishmentOfChoice
    | .administer => c.administrationOfChoice
  Finding.all [c.minority.qualifies unit, c.educationalInstitution, exerciseOfChoice]

def educationalReadings30_1 (c : EducationalClaim) (act : EducationalAct) :
    Alternatives MinorityUnit :=
  compareReadings .india .stateOrUnionTerritory (educationalRight30_1 c act)

-- Operative cl. (1A). The date input bounds when the State makes the law.
-- Supply valid calendar dates encoded as YYYYMMDD. The model uses the
-- insertion date and the supplied snapshot as inclusive limits. Dates
-- beyond the snapshot leave the applicable text unresolved.
def acquisitionEffectiveDate : Nat := 19790620
def snapshotDate : Nat := 20260910

def acquisitionTiming30_1A (lawMakingDate : NatBounds) : Finding :=
  if lawMakingDate.upper < acquisitionEffectiveDate then .no
  else if acquisitionEffectiveDate ≤ lawMakingDate.lower ∧
      lawMakingDate.upper ≤ snapshotDate then .yes
  else .unknown .evidenceGap

-- Direct findings address the effect of the amount on the cl. (1) right.
-- Use a minimum only when evidence or an authority supports an inclusive
-- minimum and monotonic sufficiency for this acquisition, in the same units.
-- The provision supplies no universal monetary formula.
inductive AmountEffect where
  | direct (restricts abrogates : Finding)
  | supportedMinimum (amount minimum : NatBounds)

def AmountEffect.preservesRight : AmountEffect → Finding
  | .direct restricts abrogates => (restricts.orElse abrogates).negate
  | .supportedMinimum amount minimum => amount.atLeast minimum

inductive AcquisitionAmount where
  | fixedByLaw (effect : AmountEffect)
  | determinedUnderLaw (effect : AmountEffect)
  | unresolved (cause : Uncertainty)

def AcquisitionAmount.preservesRight : AcquisitionAmount → Finding
  | .fixedByLaw effect => effect.preservesRight
  | .determinedUnderLaw effect => effect.preservesRight
  | .unresolved cause => .unknown cause

structure AcquisitionCase where
  lawMakingDate : NatBounds
  stateMakesLaw : Finding
  lawProvidesCompulsoryAcquisition : Finding
  propertyOfEducationalInstitution : Finding
  establishedAndAdministeredByGroup : Finding
  group : MinorityFindings
  amount : AcquisitionAmount

def acquisitionDuty30_1A (c : AcquisitionCase) (unit : MinorityUnit) : Finding :=
  Finding.all [
    acquisitionTiming30_1A c.lawMakingDate, c.stateMakesLaw,
    c.lawProvidesCompulsoryAcquisition, c.propertyOfEducationalInstitution,
    c.establishedAndAdministeredByGroup, c.group.qualifies unit
  ]

def acquisitionViolation30_1A (c : AcquisitionCase) (unit : MinorityUnit) : Finding :=
  (acquisitionDuty30_1A c unit).andAlso c.amount.preservesRight.negate

def acquisitionReadings30_1A (c : AcquisitionCase) : Alternatives MinorityUnit :=
  compareReadings .india .stateOrUnionTerritory (acquisitionViolation30_1A c)

-- Operative cl. (2). The causal finding concerns the discriminatory treatment
-- in State aid decisions and its link to management by the assessed group.
-- The clause supplies no general entitlement to aid or aid amount.
structure AidCase where
  stateAidDecision : Finding
  educationalInstitution : Finding
  managedByGroup : Finding
  group : MinorityFindings
  discriminatoryTreatment : Finding
  groupManagementWasGround : Finding

def aidViolation30_2 (c : AidCase) (unit : MinorityUnit) : Finding :=
  Finding.all [
    c.stateAidDecision, c.educationalInstitution, c.managedByGroup,
    c.group.qualifies unit, c.discriminatoryTreatment, c.groupManagementWasGround
  ]

def aidReadings30_2 (c : AidCase) : Alternatives MinorityUnit :=
  compareReadings .india .stateOrUnionTerritory (aidViolation30_2 c)

-- Amendment history. The Forty-fourth Amendment Act, 1978, s. 4 inserted
-- cl. (1A) with effect from 20 June 1979. No judicial notes are supplied.

private def group30 : MinorityFindings := ⟨⟨.no, .yes⟩, ⟨.yes, .no⟩⟩

private def acquisition30 : AcquisitionCase :=
  ⟨NatBounds.exact acquisitionEffectiveDate, .yes, .yes, .yes, .yes, group30,
    .fixedByLaw (.supportedMinimum (NatBounds.exact 99) (NatBounds.exact 100))⟩

example :
    (educationalReadings30_1 ⟨group30, .yes, .yes, .no⟩ .establish).status =
      .agreedYes ∧
    (educationalReadings30_1 ⟨group30, .yes, .yes, .no⟩ .administer).status =
      .agreedNo ∧
    (educationalReadings30_1
      ⟨⟨⟨.no, .no⟩, ⟨.yes, .no⟩⟩, .yes, .yes, .yes⟩ .establish).status =
      .disputed := by decide

example :
    acquisitionViolation30_1A acquisition30 .india = .yes ∧
    acquisitionViolation30_1A
      { acquisition30 with lawMakingDate := NatBounds.exact 19790619 } .india =
      .no ∧
    acquisitionViolation30_1A
      { acquisition30 with lawMakingDate := ⟨19790619, 19790620, by decide⟩ } .india =
      .unknown .evidenceGap := by decide

example :
    acquisitionViolation30_1A
      { acquisition30 with
        amount := .determinedUnderLaw
          (.supportedMinimum ⟨99, 100, by decide⟩ (NatBounds.exact 100)) } .india =
      .unknown .evidenceGap ∧
    acquisitionViolation30_1A
      { acquisition30 with
        amount := .fixedByLaw
          (.supportedMinimum ⟨100, 105, by decide⟩ (NatBounds.exact 100)) } .india =
      .no ∧
    acquisitionViolation30_1A
      { acquisition30 with amount := .unresolved .authorityPending } .india =
      .unknown .authorityPending := by decide

example :
    aidViolation30_2 ⟨.yes, .yes, .yes, group30, .yes, .yes⟩ .india = .yes ∧
    aidViolation30_2 ⟨.yes, .yes, .yes, group30, .yes, .no⟩ .india = .no ∧
    aidViolation30_2 ⟨.yes, .yes, .yes, group30, .yes, .unknown .evidenceGap⟩ .india =
      .unknown .evidenceGap := by decide

end IndianConstitution.MinorityCulturalEducationalRights
