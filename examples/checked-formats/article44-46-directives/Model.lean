import Lean

namespace IndianConstitution.DirectivePrinciplesCivilCodeChildhoodAndEquity

-- Article 37: these Part IV principles guide governance and lawmaking.
-- A result below is not a stand-alone judicial remedy.
inductive Finding where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

def Finding.both : Finding → Finding → Finding
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def Finding.either : Finding → Finding → Finding
  | .yes, _ | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

def Finding.negate : Finding → Finding
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

-- Both endpoints are included. None represents absent bounds.
structure Bounds where
  lower : Nat
  upper : Nat
  ordered : lower ≤ upper

def below (quantity : Option Bounds) (threshold : Nat) : Finding :=
  match quantity with
  | none => .unknown
  | some interval =>
      if interval.upper < threshold then .yes
      else if threshold ≤ interval.lower then .no
      else .unknown

-- Each case is evidence about an actual member of the assessed domain.
-- A negative witness settles the universal claim even with incomplete coverage.
def universal (domainComplete : Finding) (cases : List Finding) : Finding :=
  match cases.foldr Finding.both .yes with
  | .no => .no
  | .unknown => .unknown
  | .yes =>
      match domainComplete with
      | .yes => .yes
      | _ => .unknown

inductive Application (α : Type) where
  | outside
  | within (assessment : α)
  | uncertain (assessmentIfWithin : α)
  deriving DecidableEq, Repr

def applyWithin (eligibility : Finding) (assessment : α) : Application α :=
  match eligibility with
  | .yes => .within assessment
  | .no => .outside
  | .unknown => .uncertain assessment

-- Outside cases satisfy the conditional requirement vacuously.
def Application.requirement (assess : α → Finding) : Application α → Finding
  | .outside => .yes
  | .within item => assess item
  | .uncertain item =>
      match assess item with
      | .yes => .yes
      | _ => .unknown

-- The State supplies its choice of implementation means. A reference identifies
-- a plan in the caller's evidence. The choice carries no finding about adequacy.
inductive MeansChoice where
  | undocumented
  | openChoice
  | selected (planReference : Nat)
  deriving DecidableEq, Repr

structure StateEndeavour where
  evidence : Finding
  means : MeansChoice
  deriving DecidableEq, Repr

structure EndeavourAssessment (α : Type) where
  endeavour : StateEndeavour
  objective : α
  deriving DecidableEq, Repr

-- ART 44 | PDF 54 | State endeavour toward a nationwide civil code for citizens; meaning of uniform and evidence of reach and effort
-- The objective concerns the same code in all territorial coverage evidence.
-- The supplied wording leaves the required degree of uniformity open.
-- The two readings below test identical rules and a common framework whose
-- departures may qualify as compatible with uniformity. Compatibility is a
-- supplied assessment under the second reading.
structure CodeEvidence44 where
  secured : Finding
  reachesCitizensThroughoutIndia : Finding
  commonCivilFramework : Finding
  identicalCivilRules : Finding
  departuresCompatibleWithUniformity : Finding

inductive ReadingStatus44 where
  | agreedYes
  | agreedNo
  | disputed
  | evidenceUnresolved
  deriving DecidableEq, Repr

structure CodeReadings44 where
  identicalRules : Finding
  compatibleDepartures : Finding
  status : ReadingStatus44
  deriving DecidableEq, Repr

def assess44 (endeavour : StateEndeavour) (code : CodeEvidence44) :
    EndeavourAssessment CodeReadings44 :=
  let common := code.secured.both
    (code.reachesCitizensThroughoutIndia.both code.commonCivilFramework)
  let identical := common.both code.identicalCivilRules
  let compatible := common.both
    (code.identicalCivilRules.either code.departuresCompatibleWithUniformity)
  let status :=
    match identical, compatible with
    | .yes, .yes => ReadingStatus44.agreedYes
    | .no, .no => .agreedNo
    | .yes, .no | .no, .yes => .disputed
    | _, _ => .evidenceUnresolved
  ⟨endeavour, ⟨identical, compatible, status⟩⟩

example :
    (assess44 ⟨.unknown, .openChoice⟩ ⟨.yes, .yes, .yes, .no, .yes⟩).objective =
      ⟨.no, .yes, .disputed⟩ ∧
    (assess44 ⟨.yes, .selected 1⟩ ⟨.yes, .unknown, .yes, .yes, .yes⟩).objective =
      ⟨.unknown, .unknown, .evidenceUnresolved⟩ := by decide

-- ART 45 | PDF 54 | State endeavour to provide early childhood care and education; age, version date and service evidence
-- Legislative history (footnote 2). The Eighty-sixth Amendment Act, 2002,
-- section 3 substituted this wording effective 1 April 2010.
-- Dates are supplied as valid calendar dates encoded as YYYYMMDD, with
-- inclusive bounds for an uncertain date. The earlier wording is absent.
def substitutionEffective45 (date : Option Bounds) : Finding :=
  (below date 20100401).negate

-- Operative provision. Age counts completed years at the assessment date.
-- The service findings concern whether each provision qualifies as early
-- childhood care or education. The text supplies no service standards.
structure ChildEvidence45 where
  completedYears : Option Bounds
  earlyChildhoodCare : Finding
  earlyChildhoodEducation : Finding

def assessChild45 (child : ChildEvidence45) : Application Finding :=
  applyWithin (below child.completedYears 6)
    (child.earlyChildhoodCare.both child.earlyChildhoodEducation)

inductive Version45 (α : Type) where
  | beforeSubstitution
  | substitutedText (assessment : α)
  | effectiveDateUncertain (assessmentIfEffective : α)
  deriving DecidableEq, Repr

-- The roster's completeness concerns the population eligible at the
-- assessment date. The objective and the State's endeavour are separate findings.
def assess45 (date : Option Bounds) (endeavour : StateEndeavour)
    (rosterComplete : Finding) (children : List ChildEvidence45) :
    Version45 (EndeavourAssessment Finding) :=
  let objective := universal rosterComplete
    (children.map (fun child => (assessChild45 child).requirement id))
  let assessment : EndeavourAssessment Finding := ⟨endeavour, objective⟩
  match substitutionEffective45 date with
  | .no => .beforeSubstitution
  | .yes => .substitutedText assessment
  | .unknown => .effectiveDateUncertain assessment

example :
    assessChild45 ⟨some ⟨5, 5, by decide⟩, .yes, .no⟩ = .within .no ∧
    assessChild45 ⟨some ⟨6, 6, by decide⟩, .yes, .no⟩ = .outside ∧
    assessChild45 ⟨some ⟨5, 6, by decide⟩, .yes, .no⟩ = .uncertain .no := by decide

example :
    assess45 (some ⟨20100331, 20100331, by decide⟩) ⟨.yes, .openChoice⟩ .yes [] =
      .beforeSubstitution ∧
    assess45 (some ⟨20100401, 20100401, by decide⟩) ⟨.yes, .openChoice⟩ .yes
      [⟨some ⟨5, 5, by decide⟩, .yes, .no⟩] =
      .substitutedText ⟨⟨.yes, .openChoice⟩, .no⟩ ∧
    assess45 (some ⟨20100331, 20100401, by decide⟩) ⟨.yes, .openChoice⟩ .yes
      [⟨some ⟨5, 6, by decide⟩, .yes, .no⟩] =
      .effectiveDateUncertain ⟨⟨.yes, .openChoice⟩, .unknown⟩ := by decide

-- ART 46 | PDF 54 | Special-care promotion and protection of weaker sections, particularly Scheduled Castes and Scheduled Tribes; classification and adequacy of measures
-- The named groups qualify directly. Classification evidence comes from the
-- caller. The supplied text gives no designation process or criteria for other
-- weaker sections. Protection applies to the same beneficiaries as promotion.
structure Membership46 where
  scheduledCaste : Finding
  scheduledTribe : Finding
  weakerSection : Finding

-- Record the specifically named emphasis separately from broad eligibility.
-- No relative ordering or specific measure is implied by that label.
def Membership46.namedEmphasis (membership : Membership46) : Finding :=
  membership.scheduledCaste.either membership.scheduledTribe

def Membership46.eligible (membership : Membership46) : Finding :=
  membership.namedEmphasis.either membership.weakerSection

example :
    (Membership46.mk .no .no .yes).eligible = .yes ∧
    (Membership46.mk .no .no .yes).namedEmphasis = .no ∧
    (Membership46.mk .no .yes .unknown).namedEmphasis = .yes := by decide

structure Promotion46 where
  promotesInterests : Finding
  exercisesSpecialCare : Finding

def Promotion46.satisfied (promotion : Promotion46) : Finding :=
  promotion.promotesInterests.both promotion.exercisesSpecialCare

-- Protection findings assess measures for the beneficiary. The exploitation
-- evidence supplies findings per form and whether that inventory is exhaustive.
structure SectionEvidence46 where
  membership : Membership46
  educationalInterests : Promotion46
  economicInterests : Promotion46
  protectionFromSocialInjustice : Finding
  exploitationFormsComplete : Finding
  protectionByExploitationForm : List Finding

structure Duties46 where
  educationalPromotionWithSpecialCare : Finding
  economicPromotionWithSpecialCare : Finding
  protectionFromSocialInjustice : Finding
  protectionFromAllExploitation : Finding
  deriving DecidableEq, Repr

def Duties46.satisfied (duties : Duties46) : Finding :=
  (duties.educationalPromotionWithSpecialCare.both
    duties.economicPromotionWithSpecialCare).both
    (duties.protectionFromSocialInjustice.both duties.protectionFromAllExploitation)

def assessSection46 (item : SectionEvidence46) : Application Duties46 :=
  applyWithin item.membership.eligible
    ⟨item.educationalInterests.satisfied, item.economicInterests.satisfied,
      item.protectionFromSocialInjustice,
      universal item.exploitationFormsComplete item.protectionByExploitationForm⟩

structure Assessment46 where
  means : MeansChoice
  sections : List (Application Duties46)
  overall : Finding
  deriving DecidableEq, Repr

def assess46 (means : MeansChoice) (scopeComplete : Finding)
    (sections : List SectionEvidence46) : Assessment46 :=
  let assessments := sections.map assessSection46
  ⟨means, assessments,
    universal scopeComplete (assessments.map (Application.requirement Duties46.satisfied))⟩

private def sectionFixture46 (namedMembership formsComplete : Finding)
    (protection : List Finding) : SectionEvidence46 :=
  ⟨⟨.no, namedMembership, .no⟩, ⟨.yes, .yes⟩, ⟨.yes, .yes⟩, .yes,
    formsComplete, protection⟩

example :
    (assess46 .openChoice .yes [sectionFixture46 .yes .yes [.yes]]).overall = .yes ∧
    (assess46 .openChoice .yes [sectionFixture46 .yes .unknown [.yes]]).overall = .unknown ∧
    (assess46 .openChoice .yes [sectionFixture46 .yes .unknown [.yes, .no]]).overall = .no ∧
    (assess46 .openChoice .yes [sectionFixture46 .unknown .unknown [.yes, .no]]).overall =
      .unknown := by decide

example :
    (assess46 (.selected 1) .yes
      [⟨⟨.yes, .no, .unknown⟩, ⟨.yes, .yes⟩, ⟨.yes, .no⟩, .yes, .yes, [.yes]⟩]).overall =
      .no := by decide

end IndianConstitution.DirectivePrinciplesCivilCodeChildhoodAndEquity
