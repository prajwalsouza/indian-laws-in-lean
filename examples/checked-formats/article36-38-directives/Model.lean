import Lean

namespace IndianConstitution.DirectivePrinciplesRoleAndWelfare

inductive Truth where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

def Truth.both : Truth → Truth → Truth
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def Truth.negate : Truth → Truth
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

-- Unknown records an evidence gap within a reading. Disputed records different
-- answers across genuine readings. The alternatives remain visible even if they agree.
inductive Verdict where
  | yes
  | no
  | unknown
  | disputed
  deriving DecidableEq, Repr

def Truth.verdict : Truth → Verdict
  | .yes => .yes
  | .no => .no
  | .unknown => .unknown

inductive Readings (α : Type) where
  | single (value : α)
  | competing (first second : String × α) (further : List (String × α))

structure Finding where
  verdict : Verdict
  alternatives : List (String × Truth)
  deriving DecidableEq, Repr

def Readings.assess (readings : Readings α) (assessOne : α → Truth) : Finding :=
  match readings with
  | .single facts => ⟨(assessOne facts).verdict, []⟩
  | .competing first second further =>
      let assessNamed := fun (entry : String × α) => (entry.1, assessOne entry.2)
      let initial := assessNamed first
      let remaining := (second :: further).map assessNamed
      let agrees := remaining.all (fun entry => decide (entry.2 = initial.2))
      ⟨if agrees then initial.2.verdict else .disputed, initial :: remaining⟩

structure Bounds where
  lower : Nat
  upper : Nat
  ordered : lower ≤ upper

def Bounds.exact (value : Nat) : Bounds :=
  ⟨value, value, Nat.le_refl value⟩

-- Inclusive endpoints. With only marginal bounds, an answer must hold across
-- all admissible pairs. Evidence about dependence can support a direct judgment.
def Bounds.meets (actual required : Bounds) : Truth :=
  if required.upper ≤ actual.lower then .yes
  else if actual.upper < required.lower then .no
  else .unknown

def Bounds.atLeast (quantity : Bounds) (threshold : Nat) : Truth :=
  quantity.meets (Bounds.exact threshold)

-- Dates are civil days encoded as YYYYMMDD, with valid endpoints supplied by
-- the caller. A range includes both endpoints. None leaves the date open.
abbrev PossibleDays := Option Bounds

def snapshotDay : Nat := 20260910

def isExactDay (days : PossibleDays) (day : Nat) : Bool :=
  match days with
  | none => false
  | some range => decide (range.lower = day ∧ range.upper = day)

-- Attestation concerns the applicability of the supplied text across the
-- possible dates in the case. The snapshot establishes its own date.
def suppliedTextApplies (days : PossibleDays) (attestation : Truth) : Truth :=
  if isExactDay days snapshotDay then .yes else attestation

-- ART 36 | PDF 52 | Part IV meaning of the State; Part III and contextual meaning require external inputs

inductive StateContext where
  | ordinary
  | requiresDifferentMeaning (membershipUnderThatMeaning : Truth)
  | unresolved
  deriving DecidableEq, Repr

structure StateFacts where
  -- Supply the Part III classification from the authority relevant to the case.
  partIIIMembership : Truth
  context : StateContext
  definitionAttestation : Truth := .unknown

-- The contextual exception takes priority once established. A gap about which
-- meaning governs is represented by unresolved. Competing constructions of
-- the context can instead be supplied as separate readings.
def StateFacts.membership (facts : StateFacts) : Truth :=
  match facts.context with
  | .ordinary => facts.partIIIMembership
  | .requiresDifferentMeaning membership => membership
  | .unresolved => .unknown

def StateFacts.membershipAt (facts : StateFacts) (days : PossibleDays) : Truth :=
  match suppliedTextApplies days facts.definitionAttestation with
  | .yes => facts.membership
  | _ => .unknown

def article36 (days : PossibleDays) (readings : Readings StateFacts) : Finding :=
  readings.assess (fun facts => facts.membershipAt days)

example :
    let days := some (Bounds.exact snapshotDay)
    let ordinary : StateFacts := ⟨.yes, .ordinary, .unknown⟩
    let contrary : StateFacts := ⟨.yes, .requiresDifferentMeaning .no, .unknown⟩
    let missing : StateFacts := ⟨.yes, .unresolved, .unknown⟩
    article36 days (.competing ("Part III meaning", ordinary)
        ("contextual meaning", contrary) []) =
      ⟨.disputed, [("Part III meaning", .yes), ("contextual meaning", .no)]⟩ ∧
    (article36 days (.single missing)).verdict = .unknown := by
  decide

-- ART 37 | PDF 52 | Court enforceability, governance status and lawmaking duty; court, use, State and lawmaking classifications are case inputs

structure Article37Facts where
  forumIsCourt : Truth
  directlyEnforcesPartIVProvision : Truth
  actor : StateFacts
  makingLaws : Truth
  appliedPrinciplesInMakingLaws : Truth

structure Article37Report where
  courtEnforcementBar : Finding
  principlesFundamentalInGovernance : Truth
  stateLawmakingDutyApplies : Finding
  failureToApplyInLawmaking : Finding

-- The enforcement bar concerns enforcement of a Part IV provision. An answer
-- of no to the bar leaves the legality of any other judicial use outside this
-- rule. Governance status holds independently of judicial enforceability.
def article37 (days : PossibleDays) (attestation : Truth)
    (readings : Readings Article37Facts) : Article37Report :=
  let operative := suppliedTextApplies days attestation
  let duty := fun (facts : Article37Facts) =>
    operative.both ((facts.actor.membershipAt days).both facts.makingLaws)
  {
    courtEnforcementBar := readings.assess (fun facts =>
      operative.both (facts.forumIsCourt.both facts.directlyEnforcesPartIVProvision))
    principlesFundamentalInGovernance := operative
    stateLawmakingDutyApplies := readings.assess duty
    failureToApplyInLawmaking := readings.assess (fun facts =>
      (duty facts).both facts.appliedPrinciplesInMakingLaws.negate)
  }

-- Judicial notes and history. The supplied page gives none for Article 37.

example :
    let days := some (Bounds.exact snapshotDay)
    let facts : Article37Facts :=
      ⟨.yes, .yes, ⟨.yes, .ordinary, .unknown⟩, .yes, .no⟩
    let full := article37 days .unknown (.single facts)
    let otherUse := article37 days .unknown
      (.single { facts with directlyEnforcesPartIVProvision := .no })
    let uncertain := article37 days .unknown
      (.single { facts with makingLaws := .unknown })
    let outsideLawmaking := article37 days .unknown
      (.single { facts with makingLaws := .no })
    full.courtEnforcementBar.verdict = .yes ∧
    full.principlesFundamentalInGovernance = .yes ∧
    full.stateLawmakingDutyApplies.verdict = .yes ∧
    full.failureToApplyInLawmaking.verdict = .yes ∧
    otherUse.courtEnforcementBar.verdict = .no ∧
    uncertain.failureToApplyInLawmaking.verdict = .unknown ∧
    outsideLawmaking.failureToApplyInLawmaking.verdict = .no := by
  decide

-- ART 38 | PDF 52 | Welfare and inequality efforts; effectiveness, social conditions, interpretive scope and historical coverage require inputs

-- Amendment history. The footnotes give 20 June 1979 as the effective date
-- for renumbering the welfare provision and inserting clause (2), both under
-- section 9 of the Forty-fourth Amendment Act, 1978.
def article38AmendmentDay : Nat := 19790620

def article38AmendmentReached (days : PossibleDays) : Truth :=
  match days with
  | none => .unknown
  | some range => range.atLeast article38AmendmentDay

structure Article38TextEvidence where
  welfareProvision : Truth := .unknown
  inequalityProvision : Truth := .unknown

structure Article38Timeline where
  amendmentReached : Truth
  welfareTextApplies : Truth
  inequalityTextApplies : Truth

-- The welfare rule can apply in its unnumbered form if attested for the date.
-- The amendment date and snapshot establish points in time. Applicability at
-- another date or across a range takes provision-specific evidence.
def article38Timeline (days : PossibleDays) (text : Article38TextEvidence) :
    Article38Timeline :=
  let reached := article38AmendmentReached days
  let atAmendment := isExactDay days article38AmendmentDay
  {
    amendmentReached := reached
    welfareTextApplies :=
      if atAmendment then .yes else suppliedTextApplies days text.welfareProvision
    inequalityTextApplies :=
      reached.both (if atAmendment then .yes
        else suppliedTextApplies days text.inequalityProvision)
  }

-- Operative clause (1). The effectiveness benchmark reflects what is
-- attainable in the circumstances under the given reading. A numerical case
-- supplies a common scale with higher values indicating greater effectiveness.
inductive EffectivenessEvidence where
  | missing
  | qualitative (meetsAttainableStandard : Truth)
  | quantitative (effectiveness attainableStandard : Bounds)

def EffectivenessEvidence.meetsStandard : EffectivenessEvidence → Truth
  | .missing => .unknown
  | .qualitative answer => answer
  | .quantitative actual standard => actual.meets standard

-- The authority and the status of the choice of means come from the case.
-- An open choice is discretion. It supplies no answer about actual effort.
inductive PolicySelection where
  | unestablished
  | leftTo (authority : String)
  | selectedBy (authority measure : String)
  deriving DecidableEq, Repr

structure WelfareEffort where
  aimsAtWelfareThroughTheOrder : Truth := .unknown
  strivesToSecureOrder : Truth := .unknown
  strivesToProtectOrder : Truth := .unknown
  aimsAtJusticeThroughAllInstitutions : Truth := .unknown
  effectiveness : EffectivenessEvidence := .missing

def WelfareEffort.meetsDuty (effort : WelfareEffort) : Truth :=
  effort.aimsAtWelfareThroughTheOrder.both
    (effort.strivesToSecureOrder.both
      (effort.strivesToProtectOrder.both
        (effort.aimsAtJusticeThroughAllInstitutions.both
          effort.effectiveness.meetsStandard)))

-- Each count bounds the institutions of national life where the specified
-- dimension of justice does not inform the institution. A universal condition
-- holds when the count is zero. Partial observation needs bounds for the whole
-- domain or a missing count. The outcome is evaluated separately from effort.
structure SocialOrderEvidence where
  welfarePromotedThroughOrder : Truth := .unknown
  orderSecured : Truth := .unknown
  orderProtected : Truth := .unknown
  lackingSocialJustice : Option Bounds := none
  lackingEconomicJustice : Option Bounds := none
  lackingPoliticalJustice : Option Bounds := none

def allInstitutions (lacking : Option Bounds) : Truth :=
  match lacking with
  | none => .unknown
  | some count => (count.atLeast 1).negate

def SocialOrderEvidence.welfareTarget (evidence : SocialOrderEvidence) : Truth :=
  evidence.welfarePromotedThroughOrder.both
    (evidence.orderSecured.both
      (evidence.orderProtected.both
        ((allInstitutions evidence.lackingSocialJustice).both
          ((allInstitutions evidence.lackingEconomicJustice).both
            (allInstitutions evidence.lackingPoliticalJustice)))))

-- Operative clause (2). The evidence identifies efforts aimed at minimising
-- income inequalities or eliminating the specified non-income inequalities.
-- The text supplies the objectives and populations. Measures, values and
-- criteria for assessing the efforts come from the case.
structure PopulationEffort where
  amongIndividuals : Truth := .unknown
  amongGroupsInDifferentAreas : Truth := .unknown
  amongGroupsInDifferentVocations : Truth := .unknown

def PopulationEffort.acrossPopulations (effort : PopulationEffort) : Truth :=
  effort.amongIndividuals.both
    (effort.amongGroupsInDifferentAreas.both effort.amongGroupsInDifferentVocations)

-- One reading applies the final population qualifier to both objectives.
-- Another attaches it to the elimination objective and leaves the income
-- objective unqualified. The caller can present both on the same evidence.
inductive IncomeScope where
  | expressPopulationCoverage
  | unqualified

structure InequalityEffort where
  strivesToMinimiseIncomeInequalities : Truth := .unknown
  incomeMinimisationByPopulation : PopulationEffort := {}
  endeavoursToEliminateStatusInequalities : PopulationEffort := {}
  endeavoursToEliminateFacilitiesInequalities : PopulationEffort := {}
  endeavoursToEliminateOpportunitiesInequalities : PopulationEffort := {}

def InequalityEffort.incomeEffort (effort : InequalityEffort) (scope : IncomeScope) :
    Truth :=
  match scope with
  | .expressPopulationCoverage =>
      effort.strivesToMinimiseIncomeInequalities.both
        effort.incomeMinimisationByPopulation.acrossPopulations
  | .unqualified => effort.strivesToMinimiseIncomeInequalities

structure Article38Facts where
  actor : StateFacts
  incomeScope : IncomeScope
  welfareEffort : WelfareEffort := {}
  socialOrder : SocialOrderEvidence := {}
  inequalityEffort : InequalityEffort := {}

structure Article38Report where
  timeline : Article38Timeline
  policySelection : PolicySelection
  welfareDutyApplies : Finding
  welfareEffortShortfall : Finding
  welfareTargetReached : Finding
  inequalityDutyApplies : Finding
  incomeEffortShortfall : Finding
  statusEffortShortfall : Finding
  facilitiesEffortShortfall : Finding
  opportunitiesEffortShortfall : Finding

def article38 (days : PossibleDays) (text : Article38TextEvidence)
    (selection : PolicySelection) (readings : Readings Article38Facts) : Article38Report :=
  let timeline := article38Timeline days text
  let duty := fun (operative : Truth) (facts : Article38Facts) =>
    operative.both (facts.actor.membershipAt days)
  let welfareDuty := duty timeline.welfareTextApplies
  let inequalityDuty := duty timeline.inequalityTextApplies
  let shortfall := fun (required : Article38Facts → Truth)
      (effort : Article38Facts → Truth) =>
    readings.assess (fun facts => (required facts).both (effort facts).negate)
  {
    timeline := timeline
    policySelection := selection
    welfareDutyApplies := readings.assess welfareDuty
    welfareEffortShortfall := shortfall welfareDuty (fun facts => facts.welfareEffort.meetsDuty)
    welfareTargetReached := readings.assess (fun facts => facts.socialOrder.welfareTarget)
    inequalityDutyApplies := readings.assess inequalityDuty
    incomeEffortShortfall := shortfall inequalityDuty (fun facts =>
      facts.inequalityEffort.incomeEffort facts.incomeScope)
    statusEffortShortfall := shortfall inequalityDuty (fun facts =>
      facts.inequalityEffort.endeavoursToEliminateStatusInequalities.acrossPopulations)
    facilitiesEffortShortfall := shortfall inequalityDuty (fun facts =>
      facts.inequalityEffort.endeavoursToEliminateFacilitiesInequalities.acrossPopulations)
    opportunitiesEffortShortfall := shortfall inequalityDuty (fun facts =>
      facts.inequalityEffort.endeavoursToEliminateOpportunitiesInequalities.acrossPopulations)
  }

example :
    let before := article38Timeline (some (Bounds.exact 19790619))
      { welfareProvision := .yes }
    let effective := article38Timeline (some (Bounds.exact 19790620)) {}
    let straddles := article38Timeline (some ⟨19790619, 19790620, by decide⟩)
      { welfareProvision := .yes, inequalityProvision := .yes }
    before.welfareTextApplies = .yes ∧ before.inequalityTextApplies = .no ∧
    effective.inequalityTextApplies = .yes ∧ straddles.inequalityTextApplies = .unknown := by
  decide

example :
    let facts : Article38Facts := {
      actor := ⟨.yes, .ordinary, .unknown⟩
      incomeScope := .expressPopulationCoverage
      welfareEffort := ⟨.yes, .yes, .yes, .yes,
        .quantitative ⟨3, 5, by decide⟩ (Bounds.exact 5)⟩
      socialOrder := ⟨.yes, .yes, .yes, some (Bounds.exact 0),
        some (Bounds.exact 1), some (Bounds.exact 0)⟩
      inequalityEffort := {
        strivesToMinimiseIncomeInequalities := .yes
        incomeMinimisationByPopulation := ⟨.yes, .no, .yes⟩
        endeavoursToEliminateStatusInequalities := ⟨.yes, .yes, .unknown⟩
      }
    }
    let days := some (Bounds.exact snapshotDay)
    let report := article38 days {} (.leftTo "case authority")
      (.competing ("shared final qualifier", facts)
        ("qualifier attached to elimination", { facts with incomeScope := .unqualified }) [])
    let atBoundary := article38 days {} .unestablished
      (.single { facts with welfareEffort := { facts.welfareEffort with
        effectiveness := .quantitative (Bounds.exact 5) (Bounds.exact 5) } })
    report.incomeEffortShortfall =
      ⟨.disputed, [("shared final qualifier", .yes), ("qualifier attached to elimination", .no)]⟩ ∧
    report.statusEffortShortfall.verdict = .unknown ∧
    report.welfareEffortShortfall.verdict = .unknown ∧
    atBoundary.welfareEffortShortfall.verdict = .no ∧
    report.welfareTargetReached.verdict = .no := by
  decide

end IndianConstitution.DirectivePrinciplesRoleAndWelfare
