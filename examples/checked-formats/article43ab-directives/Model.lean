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

-- ART 43A | PDF 53 | State steps toward worker participation in industrial management. The degree of participation and suitable means remain open.

-- Printed amendment history. The Forty-second Amendment Act, 1976, s. 9
-- inserted this article with effect from 3 January 1977.
def history43A : PrintedHistory := ⟨some 19770103⟩

inductive Organisation43A where
  | undertaking
  | establishment
  | otherOrganisation
  | nonOrganisation
  | unclassified

def Organisation43A.coveredKind : Organisation43A → Finding
  | .undertaking => .yes
  | .establishment => .yes
  | .otherOrganisation => .yes
  | .nonOrganisation => .no
  | .unclassified => Finding.missing

inductive Means43A where
  | suitableLegislation
  | otherWay

structure Step43A where
  stepTaken : Finding
  aimsAtWorkerConsultationInManagement : Finding
  aimsAtWorkerRoleInManagementDecisions : Finding

inductive Reading43A where
  | managementConsultationCanSuffice
  | managementDecisionRoleRequired
  deriving DecidableEq

def Step43A.supports (step : Step43A) (reading : Reading43A) : Finding :=
  let decisionRole := step.aimsAtWorkerRoleInManagementDecisions
  let aim :=
    match reading with
    | .managementConsultationCanSuffice =>
        step.aimsAtWorkerConsultationInManagement.either decisionRole
    | .managementDecisionRoleRequired => decisionRole
  step.stepTaken.both aim

-- Consultation in management is one possible construction of participation.
-- A role in management decisions is the stronger construction tested here.
-- Both evaluate steps directed at worker participation, which may take effect
-- later. The scope test accepts engagement in any industry.
def assess43A (ctx : Context) (kind : Organisation43A) (engagedInIndustry : Finding)
    (steps : Means43A → Step43A) : ReadingReport Reading43A :=
  let scope := everyFinding [appliesOn history43A ctx, kind.coveredKind, engagedInIndustry]
  let outcome := fun reading =>
    assess scope (((steps .suitableLegislation).supports reading).either
                  ((steps .otherWay).supports reading))
  compareReadings
    (.managementConsultationCanSuffice, outcome .managementConsultationCanSuffice)
    (.managementDecisionRoleRequired, outcome .managementDecisionRoleRequired)

private def consultation43A : Means43A → Step43A
  | .suitableLegislation => ⟨.no, .no, .no⟩
  | .otherWay => ⟨.yes, .yes, .no⟩

example :
    let report := assess43A { snapshotContext with asOf := 19770103 }
      .otherOrganisation .yes consultation43A
    report.first.2 = .met ∧ report.second.2 = .unmet ∧ report.status = .disputed :=
  by decide

example :
    (assess43A { snapshotContext with asOf := 19770102 }
      .establishment .yes consultation43A).status = .settled .outsideScope ∧
    (assess43A snapshotContext .undertaking .no consultation43A).status =
      .settled .outsideScope := by decide

-- ART 43B | PDF 54 | State endeavour for four features of co-operative societies. Feature standards and authoritative applicability remain open.

-- Printed amendment history. The Ninety-seventh Amendment Act, 2011, s. 3
-- inserted this article with effect from 15 February 2012.
def history43B : PrintedHistory := ⟨some 20120215⟩

structure Endeavour43B where
  concernsCooperativeSocieties : Finding
  promotesVoluntaryFormation : Finding
  promotesAutonomousFunctioning : Finding
  promotesDemocraticControl : Finding
  promotesProfessionalManagement : Finding

-- The four findings concern State efforts to promote the named features.
-- Definitions of adequate autonomy, control and professional management, and
-- authoritative determinations about application, are external inputs.
def assess43B (ctx : Context) (effort : Endeavour43B) : Outcome :=
  assess ((appliesOn history43B ctx).both effort.concernsCooperativeSocieties)
    (everyFinding [effort.promotesVoluntaryFormation, effort.promotesAutonomousFunctioning,
      effort.promotesDemocraticControl, effort.promotesProfessionalManagement])

private def example43B : Endeavour43B := ⟨.yes, .yes, .yes, .yes, .yes⟩

example :
    assess43B { snapshotContext with asOf := 20120214 } example43B = .outsideScope ∧
    assess43B { snapshotContext with asOf := 20120215 } example43B = .met ∧
    assess43B snapshotContext { example43B with promotesVoluntaryFormation := .no } =
      .unmet := by decide

example :
    assess43B { snapshotContext with authorityApplicability := Finding.awaitingAuthority }
      { example43B with promotesProfessionalManagement := Finding.missing } =
      .undetermined ⟨true, true⟩ := by decide

-- A printed insertion date does not settle the authoritative text at arbitrary later dates.
example :
    assess43B { snapshotContext with asOf := 20200101 } example43B =
      .undetermined ⟨true, false⟩ := by decide

end IndianConstitution.DirectivePrinciplesWorkAndCooperatives
