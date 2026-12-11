import Lean

namespace IndianConstitution.DirectivePrinciplesWellbeingEnvironment

-- Article 37 places these Part IV principles outside standalone judicial
-- enforcement while treating them as fundamental in governance. The modeled
-- assessments are not judgments that a measure is valid or enforceable.
inductive Evidence where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

namespace Evidence

def both : Evidence → Evidence → Evidence
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def either : Evidence → Evidence → Evidence
  | .yes, _ | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

def negate : Evidence → Evidence
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

end Evidence

-- Both endpoints are included. The caller supplies bounds and any criterion.
-- The selected provisions supply no numerical threshold.
structure InclusiveBounds where
  lower : Nat
  upper : Nat
  ordered : lower ≤ upper

def InclusiveBounds.atLeast (bounds : InclusiveBounds) (minimum : Nat) : Evidence :=
  if minimum ≤ bounds.lower then .yes
  else if bounds.upper < minimum then .no
  else .unknown

-- Dates are valid calendar dates encoded in YYYYMMDD order.
def editionDate : Nat := 20260910

structure TimeInput where
  onDate : Nat
  operativeOnOtherDate : Evidence := .unknown

def TimeInput.atEdition : TimeInput := ⟨editionDate, .unknown⟩

def TimeInput.fromEdition (time : TimeInput) : Evidence :=
  if time.onDate = editionDate then .yes else time.operativeOnOtherDate

structure Context where
  time : TimeInput
  isStateActor : Evidence

-- The assessment concerns the directed conduct. Pending authority judgment
-- represents an open evaluative or policy choice even if the facts are known.
inductive Assessment where
  | supported
  | contrary
  | evidenceGap
  | authorityJudgmentPending
  deriving DecidableEq, Repr

inductive Finding where
  | outsideScope
  | scopeUnknown
  | inScope (assessment : Assessment)
  deriving DecidableEq, Repr

def assess (operative stateActor subject : Evidence) (assessment : Assessment) :
    Finding :=
  match (operative.both stateActor).both subject with
  | .no => .outsideScope
  | .unknown => .scopeUnknown
  | .yes => .inScope assessment

-- ART 47 | PDF 54 | Primary duties and prohibition endeavour; injury, medicinal purpose, qualifier attachment and operation on other dates require inputs.
namespace Article47

-- Operative provisions. The first three duties concern the priority the State
-- accords to outcomes for its people. The fourth concerns its endeavour to
-- bring about prohibition. A supplied assessment addresses that conduct.
inductive Duty where
  | prioritizeRaisingNutrition
  | prioritizeRaisingLivingStandards
  | prioritizeImprovingPublicHealth
  | endeavourTowardProhibition
  deriving DecidableEq, Repr

def evaluate (context : Context) (assessments : Duty → Assessment) (duty : Duty) :
    Finding :=
  assess context.time.fromEdition context.isStateActor .yes (assessments duty)

structure ConsumptionFacts where
  isConsumption : Evidence
  medicinalPurpose : Evidence
  intoxicatingDrink : Evidence
  drug : Evidence
  injuriousToHealth : Evidence

-- Readings attach the injury qualifier to drugs alone or to both categories.
-- A dispute records different results under the two readings, retaining any
-- evidence gap within each result. The medicinal exception applies to both.
inductive Readings (α : Type) where
  | agreed (result : α)
  | disputed (drugsOnly bothCategories : α)
  deriving DecidableEq, Repr

def Readings.compare [DecidableEq α] (drugsOnly bothCategories : α) : Readings α :=
  if drugsOnly = bothCategories then .agreed drugsOnly
  else .disputed drugsOnly bothCategories

def consumptionScopes (facts : ConsumptionFacts) : Evidence × Evidence :=
  let nonMedicinalConsumption := facts.isConsumption.both facts.medicinalPurpose.negate
  let drugsOnly := facts.intoxicatingDrink.either (facts.drug.both facts.injuriousToHealth)
  let bothCategories :=
    (facts.intoxicatingDrink.either facts.drug).both facts.injuriousToHealth
  (nonMedicinalConsumption.both drugsOnly, nonMedicinalConsumption.both bothCategories)

def consumptionScope (facts : ConsumptionFacts) : Readings Evidence :=
  let (drugsOnly, bothCategories) := consumptionScopes facts
  Readings.compare drugsOnly bothCategories

-- This evaluates the endeavour as applied to the supplied case.
def evaluateConsumption (context : Context) (facts : ConsumptionFacts)
    (endeavour : Assessment) : Readings Finding :=
  let (drugsOnly, bothCategories) := consumptionScopes facts
  Readings.compare
    (assess context.time.fromEdition context.isStateActor drugsOnly endeavour)
    (assess context.time.fromEdition context.isStateActor bothCategories endeavour)

-- Judicial notes and amendment history. The supplied extract gives none for Article 47.

example :
    consumptionScope ⟨.yes, .no, .yes, .no, .no⟩ = .disputed .yes .no := by decide

example :
    consumptionScope ⟨.yes, .yes, .yes, .yes, .unknown⟩ = .agreed .no ∧
    consumptionScope ⟨.yes, .unknown, .no, .yes, .yes⟩ = .agreed .unknown := by decide

-- This test uses an illustrative evidentiary criterion supplied by the
-- caller. The lower endpoint meets the criterion when it equals the minimum.
example :
    let bounds : InclusiveBounds := ⟨4, 6, by decide⟩
    consumptionScope ⟨.yes, .no, .no, .yes, bounds.atLeast 4⟩ = .agreed .yes ∧
    consumptionScope ⟨.yes, .no, .no, .yes, bounds.atLeast 6⟩ = .agreed .unknown ∧
    consumptionScope ⟨.yes, .no, .no, .yes, bounds.atLeast 7⟩ = .agreed .no := by decide

example :
    evaluate ⟨TimeInput.atEdition, .yes⟩ (fun _ => .authorityJudgmentPending)
      .prioritizeImprovingPublicHealth = .inScope .authorityJudgmentPending ∧
    evaluate ⟨⟨20260909, .unknown⟩, .yes⟩ (fun _ => .supported)
      .prioritizeImprovingPublicHealth = .scopeUnknown := by decide

end Article47

-- ART 48 | PDF 54 | Modern and scientific organisation and cattle-related steps; classifications, adequacy of conduct and operation on other dates require inputs.
namespace Article48

-- Operative provisions. The organisation limb calls for endeavour along
-- both modern and scientific lines in each branch. The particular limb
-- calls for taking steps directed at each of the three stated aims.
inductive Branch where
  | agriculture
  | animalHusbandry
  deriving DecidableEq, Repr

inductive Step where
  | preserveBreeds
  | improveBreeds
  | prohibitSlaughter
  deriving DecidableEq, Repr

inductive Duty where
  | endeavourToOrganiseOnModernAndScientificLines (branch : Branch)
  | takeSteps (aim : Step)
  deriving DecidableEq, Repr

def evaluate (context : Context) (assessments : Duty → Assessment) (duty : Duty) :
    Finding :=
  assess context.time.fromEdition context.isStateActor .yes (assessments duty)

structure CattleFacts where
  cow : Evidence
  calf : Evidence
  cattle : Evidence
  milch : Evidence
  draught : Evidence

-- Cow and calf each give independent coverage. Milch and draught each name
-- a class, not two facts that a single animal must satisfy. The inputs mean
-- legal classification, not just current capacity; the source does not
-- settle a real animal classification or the legality of enacted measures.
def cattleScope (animal : CattleFacts) : Evidence :=
  (animal.cow.either animal.calf).either
    (animal.cattle.both (animal.milch.either animal.draught))

inductive StepTarget where
  | preserveBreeds (animal : CattleFacts)
  | improveBreeds (animal : CattleFacts)
  | prohibitSlaughter (animal : CattleFacts) (isSlaughter : Evidence)

def StepTarget.aim : StepTarget → Step
  | .preserveBreeds _ => .preserveBreeds
  | .improveBreeds _ => .improveBreeds
  | .prohibitSlaughter _ _ => .prohibitSlaughter

def StepTarget.scope : StepTarget → Evidence
  | .preserveBreeds animal | .improveBreeds animal => cattleScope animal
  | .prohibitSlaughter animal isSlaughter => (cattleScope animal).both isSlaughter

-- A proposed case supplies the target for the steps assessment. The general
-- duty can be assessed through evaluate without a particular animal or act.
def evaluateTarget (context : Context) (assessments : Step → Assessment)
    (target : StepTarget) : Finding :=
  assess context.time.fromEdition context.isStateActor target.scope (assessments target.aim)

-- Judicial notes and amendment history. The supplied extract gives none for Article 48.

example :
    cattleScope ⟨.no, .yes, .yes, .no, .no⟩ = .yes ∧
    cattleScope ⟨.no, .no, .yes, .no, .yes⟩ = .yes ∧
    cattleScope ⟨.no, .no, .yes, .yes, .no⟩ = .yes ∧
    cattleScope ⟨.no, .no, .yes, .no, .no⟩ = .no ∧
    cattleScope ⟨.no, .no, .yes, .unknown, .no⟩ = .unknown := by decide

example :
    let context : Context := ⟨TimeInput.atEdition, .yes⟩
    let cow : CattleFacts := ⟨.yes, .no, .yes, .unknown, .unknown⟩
    evaluateTarget context (fun _ => .evidenceGap) (.preserveBreeds cow) =
      .inScope .evidenceGap ∧
    evaluateTarget context (fun _ => .supported) (.prohibitSlaughter cow .no) =
      .outsideScope ∧
    evaluateTarget context (fun _ => .supported) (.prohibitSlaughter cow .unknown) =
      .scopeUnknown := by decide

end Article48

-- ART 48A | PDF 54 | Environmental protection and improvement, forest and wild life safeguards; country connection, adequacy of endeavour and later operation require inputs.
namespace Article48A

-- Amendment history, PDF 54 footnote 3. Section 10 of the Forty-second
-- Amendment Act, 1976 inserted Article 48A with effect from 3 January 1977.
-- Judicial notes. The supplied extract gives none for Article 48A.
def commencement : Nat := 19770103

def operative (time : TimeInput) : Evidence :=
  if time.onDate < commencement then .no
  else if time.onDate ≤ editionDate then .yes
  else time.operativeOnOtherDate

-- Operative provisions. Each constructor identifies an aim of State
-- endeavour. Forest and wild life safeguarding refer to those of the country.
inductive Aim where
  | protectEnvironment
  | improveEnvironment
  | safeguardForests
  | safeguardWildLife
  deriving DecidableEq, Repr

def evaluate (context : Context) (assessments : Aim → Assessment) (aim : Aim) :
    Finding :=
  assess (operative context.time) context.isStateActor .yes (assessments aim)

-- Subject evidence concerns whether the proposed case concerns the named
-- subject. The country-connection input applies to the two safeguarding aims.
def subjectScope (aim : Aim) (isNamedSubject ofCountry : Evidence) : Evidence :=
  match aim with
  | .protectEnvironment | .improveEnvironment => isNamedSubject
  | .safeguardForests | .safeguardWildLife => isNamedSubject.both ofCountry

def evaluateSubject (context : Context) (aim : Aim) (isNamedSubject ofCountry : Evidence)
    (endeavour : Assessment) : Finding :=
  assess (operative context.time) context.isStateActor
    (subjectScope aim isNamedSubject ofCountry) endeavour

example :
    operative ⟨19770102, .unknown⟩ = .no ∧
    operative ⟨19770103, .unknown⟩ = .yes ∧
    operative TimeInput.atEdition = .yes ∧
    operative ⟨20260911, .unknown⟩ = .unknown := by decide

example :
    let context : Context := ⟨TimeInput.atEdition, .yes⟩
    evaluateSubject context .safeguardForests .yes .no .supported = .outsideScope ∧
    evaluateSubject context .safeguardWildLife .yes .unknown .supported = .scopeUnknown ∧
    evaluateSubject context .safeguardWildLife .yes .yes .supported =
      .inScope .supported := by decide

end Article48A

end IndianConstitution.DirectivePrinciplesWellbeingEnvironment
