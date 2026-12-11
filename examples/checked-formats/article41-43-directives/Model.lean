import Lean

namespace IndianConstitution.DirectivePrinciplesWorkAndCooperatives

/-
Source: official Constitution of India, 10 September 2026, PDF pp. 53–54.
https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf

These are Part IV directives, not court-enforceable provisions under Article 37.
A result of 'met' or 'unmet' is relative to the supplied evidence and reading;
it does not decide a remedy, judicial interpretation or overall compliance.

Union of India v. Rajendra N. Shah (20 July 2021), majority opinion at para. 77,
distinguishes the Part IXB ruling from the unstruck addition of Article 43B.
https://api.sci.gov.in/supremecourt/2013/21321/21321_2013_32_1501_28728_Judgement_20-Jul-2021.pdf
Do not infer the full validity of Part IXB from Article 43B.
-/

structure OpenQuestions where
  evidence : Bool
  authority : Bool
  deriving DecidableEq

def OpenQuestions.merge (a b : OpenQuestions) : OpenQuestions :=
  ⟨a.evidence || b.evidence, a.authority || b.authority⟩

inductive Finding where
  | yes
  | no
  | unknown (openQuestions : OpenQuestions)
  deriving DecidableEq

def Finding.missing : Finding := .unknown ⟨true, false⟩

-- Use when a determination is left to the competent authority and is pending.
-- Which authority is competent and what it may decide are supplied inputs.
def Finding.awaitingAuthority : Finding := .unknown ⟨false, true⟩

def Finding.both : Finding → Finding → Finding
  | .no, _ => .no
  | _, .no => .no
  | .yes, b => b
  | a, .yes => a
  | .unknown a, .unknown b => .unknown (a.merge b)

def Finding.either : Finding → Finding → Finding
  | .yes, _ => .yes
  | _, .yes => .yes
  | .no, b => b
  | a, .no => a
  | .unknown a, .unknown b => .unknown (a.merge b)

def everyFinding (xs : List Finding) : Finding :=
  xs.foldr Finding.both .yes

inductive Outcome where
  | outsideScope
  | met
  | unmet
  | undetermined (openQuestions : OpenQuestions)
  deriving DecidableEq

-- The finding is relative to the directive, facts and reading under assessment.
def assess (scope showing : Finding) : Outcome :=
  match scope, showing with
  | .no, _ => .outsideScope
  | .yes, .yes => .met
  | .yes, .no => .unmet
  | .yes, .unknown q => .undetermined q
  | .unknown a, .unknown b => .undetermined (a.merge b)
  | .unknown q, _ => .undetermined q

inductive ReadingStatus where
  | settled (outcome : Outcome)
  | undetermined (openQuestions : OpenQuestions)
  | disputed
  deriving DecidableEq

structure ReadingReport (Reading : Type) where
  first : Reading × Outcome
  second : Reading × Outcome
  status : ReadingStatus

def compareReadings {Reading : Type} (first second : Reading × Outcome) :
    ReadingReport Reading :=
  let status :=
    match first.2, second.2 with
    | .undetermined a, .undetermined b => ReadingStatus.undetermined (a.merge b)
    | .undetermined q, _ => .undetermined q
    | _, .undetermined q => .undetermined q
    | a, b => if a = b then .settled a else .disputed
  ⟨first, second, status⟩

structure InclusiveBounds where
  lower : Nat
  upper : Nat
  ordered : lower ≤ upper

inductive Quantity where
  | missing
  | bounded (bounds : InclusiveBounds)

def Quantity.exact (n : Nat) : Quantity :=
  .bounded ⟨n, n, Nat.le_refl n⟩

-- Both quantities must use a common scale. Endpoints are inclusive.
def atMost (required available : Quantity) : Finding :=
  match required, available with
  | .bounded r, .bounded a =>
      if r.upper ≤ a.lower then .yes
      else if a.upper < r.lower then .no
      else Finding.missing
  | _, _ => Finding.missing

-- Dates are valid Gregorian calendar dates supplied as YYYYMMDD.
abbrev CivilDate := Nat

def snapshotDate : CivilDate := 20260910

structure PrintedHistory where
  insertedOn : Option CivilDate

structure Context where
  asOf : CivilDate
  authorityApplicability : Finding
  textOnOtherDate : Finding := Finding.missing

def textInForce (history : PrintedHistory) (ctx : Context) : Finding :=
  if ctx.asOf = snapshotDate then .yes
  else
    match history.insertedOn with
    | some start =>
        if ctx.asOf < start then .no
        else if ctx.asOf = start then .yes
        else ctx.textOnOtherDate
    | none => ctx.textOnOtherDate

-- The printed chronology supplies the textual dates. A separate input captures
-- any authoritative determination affecting application to the matter assessed.
-- The supplied pages contain no judicial notes.
def appliesOn (history : PrintedHistory) (ctx : Context) : Finding :=
  (textInForce history ctx).both ctx.authorityApplicability

private def snapshotContext : Context :=
  { asOf := snapshotDate, authorityApplicability := .yes }

-- ART 41 | PDF 53 | Effective provision within economic capacity and development. Case-qualifier scope and limits require interpretation and evidence.

-- Printed history. No commencement date is supplied for this article.
def history41 : PrintedHistory := ⟨none⟩

inductive Right41 where
  | work
  | education
  | publicAssistance
  deriving DecidableEq

structure Cases41 where
  unemployment : Finding
  oldAge : Finding
  sickness : Finding
  disablement : Finding
  otherUndeservedWant : Finding

def Cases41.qualifies (facts : Cases41) : Finding :=
  facts.unemployment.either (facts.oldAge.either
    (facts.sickness.either (facts.disablement.either facts.otherUndeservedWant)))

inductive Capacity41 where
  | assessed (withinEconomicCapacity : Finding)
  | comparable (required available : Quantity)

def Capacity41.withinLimits : Capacity41 → Finding
  | .assessed f => f
  | .comparable required available => atMost required available

structure Provision41 where
  capacity : Capacity41
  withinDevelopmentLimits : Finding
  effectiveProvision : Finding

inductive Reading41 where
  | casesQualifyAssistance
  | casesQualifyAllRights
  deriving DecidableEq

def caseScope41 (reading : Reading41) (right : Right41) (facts : Cases41) :
    Finding :=
  match reading, right with
  | .casesQualifyAssistance, .work => .yes
  | .casesQualifyAssistance, .education => .yes
  | _, _ => facts.qualifies

-- Assess effective State provision for a right at the scale submitted for review.
-- The text supplies no economic scale, development metric or test for undeserved
-- want. A finding about one scale leaves other scales open for assessment.
def assess41 (ctx : Context) (right : Right41) (facts : Cases41)
    (provision : Provision41) : ReadingReport Reading41 :=
  let limits := provision.capacity.withinLimits.both provision.withinDevelopmentLimits
  let commonScope := (appliesOn history41 ctx).both limits
  let outcome := fun reading =>
    assess (commonScope.both (caseScope41 reading right facts)) provision.effectiveProvision
  compareReadings
    (.casesQualifyAssistance, outcome .casesQualifyAssistance)
    (.casesQualifyAllRights, outcome .casesQualifyAllRights)

private def noCases41 : Cases41 := ⟨.no, .no, .no, .no, .no⟩

private def example41 (available : Quantity) : Provision41 :=
  ⟨.comparable (Quantity.exact 10) available, .yes, .no⟩

-- Capacity exactly at the required amount leaves a live disagreement on work.
example :
    let report := assess41 snapshotContext .work noCases41 (example41 (Quantity.exact 10))
    report.first.2 = .unmet ∧ report.second.2 = .outsideScope ∧
      report.status = .disputed := by decide

-- Widening the capacity evidence across the threshold changes the answer.
example :
    (assess41 snapshotContext .work noCases41
      (example41 (.bounded ⟨9, 10, by decide⟩))).status =
      .undetermined ⟨true, false⟩ := by decide

example :
    (assess41 snapshotContext .work noCases41
      (example41 (Quantity.exact 9))).status = .settled .outsideScope := by decide

example :
    (assess41 snapshotContext .publicAssistance
      { noCases41 with otherUndeservedWant := Finding.missing }
      (example41 (Quantity.exact 10))).status =
      .undetermined ⟨true, false⟩ := by decide

-- ART 42 | PDF 53 | State provision for just and humane work conditions and maternity relief. Standards and the form and extent of relief remain open.

-- Printed history. No commencement date is supplied for this article.
def history42 : PrintedHistory := ⟨none⟩

structure Provision42 where
  workConditionsProvision : Finding
  securesJustConditions : Finding
  securesHumaneConditions : Finding
  maternityReliefProvision : Finding

-- The findings concern what the State makes provision to secure. The text
-- supplies no quantified work standard, eligibility rule or relief schedule.
def assess42 (ctx : Context) (provision : Provision42) : Outcome :=
  assess (appliesOn history42 ctx) (everyFinding
    [provision.workConditionsProvision, provision.securesJustConditions,
     provision.securesHumaneConditions, provision.maternityReliefProvision])

example :
    assess42 snapshotContext ⟨.yes, .yes, .yes, .yes⟩ = .met ∧
    assess42 snapshotContext ⟨.yes, .yes, .yes, .no⟩ = .unmet ∧
    assess42 snapshotContext ⟨.yes, .yes, Finding.awaitingAuthority, .yes⟩ =
      .undetermined ⟨false, true⟩ := by decide

-- ART 43 | PDF 53 | Endeavours for all workers and for rural cottage industries. Living standards, adequacy of effort and choice of means remain open.

-- Printed history. No commencement date is supplied for this article.
def history43 : PrintedHistory := ⟨none⟩

inductive WorkerClass43 where
  | agricultural
  | industrial
  | other

inductive Aim43 where
  | work
  | livingWage
  | conditionsForDecentStandardOfLife
  | conditionsForFullEnjoymentOfLeisure
  | conditionsForSocialOpportunities
  | conditionsForCulturalOpportunities

inductive Means43 where
  | suitableLegislation
  | economicOrganisation
  | otherWay

inductive CottageBasis43 where
  | individual
  | cooperative

structure CottageEffort43 where
  ruralArea : Finding
  cottageIndustry : Finding
  effortToPromote : Finding

def CottageEffort43.supportsClause (effort : CottageEffort43) : Finding :=
  everyFinding [effort.ruralArea, effort.cottageIndustry, effort.effortToPromote]

structure Endeavour43 where
  -- Each entry concerns effort through this means toward the aim for all
  -- workers in the class. Several means can contribute to the same aim.
  workerEffort : WorkerClass43 → Aim43 → Means43 → Finding
  cottageEffort : CottageBasis43 → CottageEffort43

def workerAim43 (effort : Endeavour43) (kind : WorkerClass43) (aim : Aim43) :
    Finding :=
  let byMeans := effort.workerEffort kind aim
  (byMeans .suitableLegislation).either
    ((byMeans .economicOrganisation).either (byMeans .otherWay))

def workers43 (effort : Endeavour43) : Finding :=
  let aims : List Aim43 :=
    [.work, .livingWage, .conditionsForDecentStandardOfLife,
     .conditionsForFullEnjoymentOfLeisure, .conditionsForSocialOpportunities,
     .conditionsForCulturalOpportunities]
  let kinds : List WorkerClass43 := [.agricultural, .industrial, .other]
  everyFinding (kinds.map (fun kind => everyFinding (aims.map (workerAim43 effort kind))))

def cottages43 (effort : Endeavour43) : Finding :=
  (effort.cottageEffort .individual).supportsClause.either
    (effort.cottageEffort .cooperative).supportsClause

-- The showing concerns State endeavour for each aim and the particular cottage
-- industry clause. Living-wage levels and achievement of the aims are separate
-- factual questions. The input supplies judgments about coverage and effort.
def assess43 (ctx : Context) (effort : Endeavour43) : Outcome :=
  assess (appliesOn history43 ctx) ((workers43 effort).both (cottages43 effort))

private def example43 (livingWage : Finding) (rural : Finding) : Endeavour43 :=
  { workerEffort := fun _ aim means =>
      match aim, means with
      | .livingWage, .economicOrganisation => livingWage
      | .livingWage, _ => .no
      | _, .suitableLegislation => .yes
      | _, _ => .no
    cottageEffort := fun basis =>
      match basis with
      | .individual => ⟨.yes, .yes, .no⟩
      | .cooperative => ⟨rural, .yes, .yes⟩ }

example :
    assess43 snapshotContext (example43 .yes .yes) = .met ∧
    assess43 snapshotContext (example43 .no .yes) = .unmet ∧
    assess43 snapshotContext (example43 .yes .no) = .unmet ∧
    assess43 snapshotContext (example43 .yes Finding.missing) =
      .undetermined ⟨true, false⟩ := by decide

end IndianConstitution.DirectivePrinciplesWorkAndCooperatives
