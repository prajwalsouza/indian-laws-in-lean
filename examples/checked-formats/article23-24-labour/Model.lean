import Lean

namespace IndianConstitution.ExploitationAndChildLabour

/- Source: Constitution of India as on 10 September 2026, printed p. 14 (PDF p. 45).
https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=45
These are conditional text models, not conclusions about case law or any actual worker.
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

def disj : Evidence → Evidence → Evidence
  | .yes, _ | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

def neg : Evidence → Evidence
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

end Evidence

-- Days use a common caller-supplied scale. The edition date identifies the
-- text. The caller supplies its applicability and the facts on the event day.
structure EventTime where
  day : Nat
  suppliedTextAppliesOn : Nat → Evidence

structure Reading (α : Type) where
  label : String
  value : α
  deriving Repr

-- Hold the factual evidence fixed across readings. The first entry serves
-- as a reference for detecting disagreement and carries no legal priority.
structure Readings (α : Type) where
  first : Reading α
  alternatives : List (Reading α)
  deriving Repr

def Readings.map (f : α → β) (rs : Readings α) : Readings β :=
  ⟨⟨rs.first.label, f rs.first.value⟩,
    rs.alternatives.map (fun r => ⟨r.label, f r.value⟩)⟩

-- A missing fact is not itself a conflict between two definite readings.
-- Both flags can be true if both a yes and a no are present alongside an unknown.
def Readings.isUnresolvedOn (rs : Readings α) (question : α → Evidence) : Bool :=
  ((rs.first :: rs.alternatives).map (fun r => question r.value)).contains .unknown

def Readings.disputedOn (rs : Readings α) (question : α → Evidence) : Bool :=
  let values := (rs.first :: rs.alternatives).map (fun r => question r.value)
  values.contains .yes && values.contains .no

structure Assessment (α : Type) where
  textApplies : Evidence
  -- These findings are conditional on applicability of the supplied text.
  underText : Readings α
  deriving Repr

def Assessment.disputed (assessment : Assessment Evidence) : Bool :=
  assessment.underText.disputedOn id

def Assessment.unresolved (assessment : Assessment Evidence) : Bool :=
  assessment.underText.isUnresolvedOn id

def assessAt (time : EventTime) (readingsOn : Nat → Readings α)
    (rule : α → β) : Assessment β :=
  ⟨time.suppliedTextAppliesOn time.day, (readingsOn time.day).map rule⟩

-- ART 23 | PDF 45 | Both clauses. State status, public purpose, labour similarity, discrimination grounds and governing punishment law are inputs.
namespace Article23

structure Grounds where
  religion : Evidence := .unknown
  race : Evidence := .unknown
  caste : Evidence := .unknown
  classGround : Evidence := .unknown
  otherGround : Evidence := .unknown

-- Each input concerns an actual ground of the discrimination at issue.
-- Several listed grounds can coexist. An established additional ground
-- defeats exclusivity, and an unresolved additional ground can leave it open.
-- classGround uses the printed category without narrowing its legal meaning.
-- A negative result here does not clear discrimination under other provisions.
def Grounds.listedOnly (g : Grounds) : Evidence :=
  (((g.religion.disj g.race).disj g.caste).disj g.classGround).conj
    g.otherGround.neg

-- Clause (2) preserves the State's choice about imposing compulsory public
-- service. These readings differ on the effect of discriminatory terms on
-- the clause (1) labour prohibition. Both recognize the clause (2) duty.
inductive SavingReading where
  | independentDiscriminationDuty
  | discriminationLimitsSaving
  deriving DecidableEq, Repr

-- The service predicates concern the same imposition as the labour facts.
-- The source leaves the classification of begar, similarity and public
-- purpose to inputs, along with whether the actor qualifies as the State.
structure Facts where
  humanTrafficking : Evidence := .unknown
  begar : Evidence := .unknown
  similarForcedLabour : Evidence := .unknown
  imposedByState : Evidence := .unknown
  compulsoryService : Evidence := .unknown
  publicPurpose : Evidence := .unknown
  discrimination : Evidence := .unknown
  grounds : Grounds := {}

structure Input where
  facts : Facts
  savingReading : SavingReading

structure Result where
  publicServiceBasis : Evidence
  clause2DiscriminationBreach : Evidence
  savingForLabour : Evidence
  clause1Contravention : Evidence
  offencePunishableAccordingToLaw : Evidence
  deriving DecidableEq, Repr

def evaluate (input : Input) : Result :=
  let f := input.facts
  let publicService :=
    (f.imposedByState.conj f.compulsoryService).conj f.publicPurpose
  let listedDiscrimination := f.discrimination.conj f.grounds.listedOnly
  let breach := publicService.conj listedDiscrimination
  let saving := match input.savingReading with
    | .independentDiscriminationDuty => publicService
    | .discriminationLimitsSaving => publicService.conj listedDiscrimination.neg
  let labour := f.begar.disj f.similarForcedLabour
  -- The saving concerns the imposition of service. An established
  -- trafficking finding independently establishes the clause (1) offence.
  let contravention := f.humanTrafficking.disj (labour.conj saving.neg)
  ⟨publicService, breach, saving, contravention, contravention⟩

-- The saving leaves the State a choice within its terms. Its applicability
-- describes this imposition and leaves the source of the State's power open.
-- Clause (1) classifies its own contravention as an offence. The penalty,
-- governing law date and any discretion over punishment depend on law.
inductive PunishmentRule where
  | unresolved
  | fixedByGoverningLaw
  | discretionUnderGoverningLaw
  deriving DecidableEq, Repr

structure PunishmentAuthority where
  governingLawDay : Nat
  ruleOn : Nat → PunishmentRule

structure Review where
  operative : Assessment Result
  -- Governing-law classification, conditional on an applicable offence.
  punishmentRule : PunishmentRule
  deriving Repr

def review (time : EventTime) (inputsOn : Nat → Readings Input)
    (authority : PunishmentAuthority) : Review :=
  ⟨assessAt time inputsOn evaluate, authority.ruleOn authority.governingLawDay⟩

-- Judicial notes and history. The supplied page gives none for Article 23.

private def service : Facts :=
  { humanTrafficking := .no, begar := .yes, imposedByState := .yes,
    compulsoryService := .yes, publicPurpose := .yes, discrimination := .yes,
    grounds := { religion := .yes, caste := .yes, otherGround := .no } }

private def serviceReadings : Readings Input :=
  ⟨⟨"Independent discrimination duty", ⟨service, .independentDiscriminationDuty⟩⟩,
    [⟨"Discrimination limits the saving", ⟨service, .discriminationLimitsSaving⟩⟩]⟩

example :
    (serviceReadings.map evaluate).disputedOn Result.clause1Contravention = true ∧
    (serviceReadings.map evaluate).disputedOn Result.clause2DiscriminationBreach = false ∧
    (evaluate ⟨service, .independentDiscriminationDuty⟩).clause2DiscriminationBreach =
      .yes ∧
    (evaluate ⟨service, .independentDiscriminationDuty⟩).offencePunishableAccordingToLaw =
      .no ∧
    (evaluate ⟨service, .discriminationLimitsSaving⟩).offencePunishableAccordingToLaw =
      .yes := by decide

private def withOtherGround (other : Evidence) : Facts :=
  { service with grounds := { service.grounds with otherGround := other } }

example :
    (evaluate ⟨withOtherGround .unknown, .discriminationLimitsSaving⟩).offencePunishableAccordingToLaw =
      .unknown ∧
    (evaluate ⟨withOtherGround .yes, .discriminationLimitsSaving⟩).clause2DiscriminationBreach =
      .no ∧
    (evaluate ⟨withOtherGround .yes, .discriminationLimitsSaving⟩).offencePunishableAccordingToLaw =
      .no := by decide

example :
    (evaluate ⟨{ service with humanTrafficking := .yes },
      .independentDiscriminationDuty⟩).offencePunishableAccordingToLaw = .yes ∧
    (evaluate ⟨{ service with publicPurpose := .no },
      .independentDiscriminationDuty⟩).offencePunishableAccordingToLaw = .yes := by decide

example :
    (review ⟨9, fun _ => .yes⟩ (fun _ => serviceReadings)
      ⟨10, fun day => if day = 10 then .discretionUnderGoverningLaw else .unresolved⟩).punishmentRule =
      .discretionUnderGoverningLaw := by decide

end Article23

-- ART 24 | PDF 45 | Employment below fourteen in a factory, mine or other hazardous work. Age at the event and work classifications are inputs.
namespace Article24

-- Inclusive bounds on completed years at the time of the work. Zero is the
-- natural lower bound. An absent upper bound leaves all higher ages possible.
structure AgeBounds where
  lower : Nat
  upper : Option Nat
  ordered : match upper with
    | none => True
    | some hi => lower ≤ hi

def AgeBounds.exact (age : Nat) : AgeBounds :=
  ⟨age, some age, Nat.le_refl age⟩

def AgeBounds.unknown : AgeBounds :=
  ⟨0, none, True.intro⟩

def AgeBounds.below (age : AgeBounds) (threshold : Nat) : Evidence :=
  if threshold ≤ age.lower then .no
  else
    match age.upper with
    | some hi => if hi < threshold then .yes else .unknown
    | none => .unknown

-- The caller supplies age bounds and work classifications for the event
-- day. The text supplies the age cutoff and leaves the work categories
-- undefined. Separate engagement inputs track the two forms of coverage.
structure Facts where
  age : AgeBounds := AgeBounds.unknown
  employedToWork : Evidence := .unknown
  factory : Evidence := .unknown
  mine : Evidence := .unknown
  engagedInEmployment : Evidence := .unknown
  otherHazardousEmployment : Evidence := .unknown

-- Factory or mine employment suffices for the work condition independently
-- of hazard. Article 24 specifies no authority empowered to waive the rule.
-- Supply alternative legal classifications as labeled readings of the facts.
def prohibited (f : Facts) : Evidence :=
  let factoryOrMine := f.employedToWork.conj (f.factory.disj f.mine)
  let otherHazard := f.engagedInEmployment.conj f.otherHazardousEmployment
  (f.age.below 14).conj (factoryOrMine.disj otherHazard)

def review (time : EventTime) (factsOn : Nat → Readings Facts) : Assessment Evidence :=
  assessAt time factsOn prohibited

-- Judicial notes and history. The supplied page gives none for Article 24.

private def factoryWork (age : AgeBounds) : Facts :=
  { age := age, employedToWork := .yes, factory := .yes }

example :
    prohibited (factoryWork ⟨12, some 13, by decide⟩) = .yes ∧
    prohibited (factoryWork ⟨13, some 14, by decide⟩) = .unknown ∧
    prohibited (factoryWork (AgeBounds.exact 14)) = .no ∧
    prohibited (factoryWork ⟨14, none, True.intro⟩) = .no := by decide

private def otherWork (hazard : Evidence) : Facts :=
  { age := AgeBounds.exact 13, factory := .no, mine := .no,
    engagedInEmployment := .yes, otherHazardousEmployment := hazard }

private def hazardReadings : Readings Facts :=
  ⟨⟨"Hazardous employment", otherWork .yes⟩,
    [⟨"Outside the hazardous category", otherWork .no⟩]⟩

example :
    prohibited (otherWork .unknown) = .unknown ∧
    prohibited (otherWork .no) = .no ∧
    prohibited (otherWork .yes) = .yes ∧
    (review ⟨0, fun _ => .yes⟩ (fun _ => hazardReadings)).disputed = true :=
  by decide

private def factoryWorkOn (day : Nat) : Readings Facts :=
  ⟨⟨"Established factory employment",
    factoryWork (AgeBounds.exact (if day < 10 then 13 else 14))⟩, []⟩

example :
    (review ⟨9, fun _ => .unknown⟩ factoryWorkOn).textApplies = .unknown ∧
    (review ⟨9, fun _ => .unknown⟩ factoryWorkOn).underText.first.value = .yes ∧
    (review ⟨10, fun _ => .yes⟩ factoryWorkOn).underText.first.value = .no :=
  by decide

private def incompleteReadings : Readings Facts :=
  ⟨⟨"Hazard not yet established", otherWork .unknown⟩,
    [⟨"Hazardous employment", otherWork .yes⟩]⟩

example :
    (review ⟨0, fun _ => .yes⟩ (fun _ => incompleteReadings)).unresolved = true ∧
    (review ⟨0, fun _ => .yes⟩ (fun _ => incompleteReadings)).disputed = false ∧
    (review ⟨0, fun _ => .yes⟩ (fun _ => hazardReadings)).unresolved = false := by decide

private def mineWork : Facts :=
  { age := AgeBounds.exact 13, employedToWork := .yes, factory := .no, mine := .yes,
    engagedInEmployment := .no, otherHazardousEmployment := .no }

example : prohibited mineWork = .yes := by decide

end Article24

end IndianConstitution.ExploitationAndChildLabour
