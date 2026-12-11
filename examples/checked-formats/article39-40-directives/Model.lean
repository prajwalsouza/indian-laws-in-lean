import Lean

namespace IndianConstitution.DirectivePrinciplesPolicyAndPanchayats

/-!
Text checked against the Legislative Department's 10 September 2026 edition,
PDF pages 52–53 (printed pp. 21–22). This is a Part IV policy-objective model,
not a test for a directly enforceable right. The alternatives for 39(c) and 40
are textual sensitivity tests, not a finding of a doctrinal split or a ruling
for either reading. Article 39(b) takes the legally relevant resource set and
common-good criteria as inputs; it does not decide which resources qualify.

The caller must establish that an evidence set is complete for its stated scope.
Unknown policy judgments stay open; no numeric threshold is attributed to the
Constitution and a positive result only covers the supplied evidence scope.
-/

structure Uncertainty where
  missingFacts : Bool := false
  impreciseEvidence : Bool := false
  awaitingAuthority : Bool := false
  deriving DecidableEq, Repr

def Uncertainty.merge (a b : Uncertainty) : Uncertainty :=
  ⟨a.missingFacts || b.missingFacts, a.impreciseEvidence || b.impreciseEvidence,
    a.awaitingAuthority || b.awaitingAuthority⟩

inductive Finding where
  | yes
  | no
  | unknown (reason : Uncertainty)
  deriving DecidableEq, Repr

def Finding.gap : Finding := .unknown { missingFacts := true }
def Finding.imprecise : Finding := .unknown { impreciseEvidence := true }
def Finding.pending : Finding := .unknown { awaitingAuthority := true }

def Finding.negate : Finding → Finding
  | .yes => .no
  | .no => .yes
  | .unknown reason => .unknown reason

def Finding.both : Finding → Finding → Finding
  | .no, _ => .no
  | _, .no => .no
  | .yes, b => b
  | a, .yes => a
  | .unknown a, .unknown b => .unknown (a.merge b)

def Finding.either (a b : Finding) : Finding :=
  (a.negate.both b.negate).negate

def Finding.implies (condition conclusion : Finding) : Finding :=
  condition.negate.either conclusion

inductive Coverage where
  | complete
  | openReview (reason : Uncertainty)
  deriving DecidableEq, Repr

structure Review (α : Type) where
  items : List α
  coverage : Coverage

def Review.every (review : Review α) (check : α → Finding) : Finding :=
  let remainder :=
    match review.coverage with
    | .complete => Finding.yes
    | .openReview reason => Finding.unknown reason
  review.items.foldr (fun item result => (check item).both result) remainder

def Review.anyFinding (review : Review α) (check : α → Finding) : Finding :=
  (review.every fun item => (check item).negate).negate

structure Bounds where
  lower : Nat
  upper : Nat
  ordered : lower ≤ upper

inductive Quantity where
  | bounded (bounds : Bounds)
  | unknown (reason : Uncertainty)

/-- Quantities must use the same units. Both endpoints are included. -/
def Quantity.compare (rule : Bounds → Bounds → Finding) :
    Quantity → Quantity → Finding
  | .bounded a, .bounded b => rule a b
  | .unknown a, .unknown b => .unknown (a.merge b)
  | .unknown reason, .bounded _ => .unknown reason
  | .bounded _, .unknown reason => .unknown reason

def Quantity.atLeast (actual minimum : Quantity) : Finding :=
  Quantity.compare (fun a b =>
    if b.upper ≤ a.lower then .yes
    else if a.upper < b.lower then .no
    else .imprecise) actual minimum

-- Overlapping intervals alone do not establish equal values.
def Quantity.equalTo (left right : Quantity) : Finding :=
  Quantity.compare (fun a b =>
    if a.upper < b.lower ∨ b.upper < a.lower then .no
    else if a.lower = a.upper ∧ b.lower = b.upper ∧ a.lower = b.lower then .yes
    else .imprecise) left right

inductive ReadingStatus where
  | supported
  | contradicted
  | unresolved
  | disputed
  deriving DecidableEq, Repr

def Finding.status : Finding → ReadingStatus
  | .yes => .supported
  | .no => .contradicted
  | .unknown _ => .unresolved

structure ReadingResults (α : Type) where
  alternatives : List (α × Finding)
  status : ReadingStatus
  deriving Repr

-- A change in the answer across readings is disputed. Different causes
-- of uncertainty alone leave the result unresolved.
def compareReadings (first : α) (others : List α)
    (assess : α → Finding) : ReadingResults α :=
  let firstFinding := assess first
  let remaining := others.map fun reading => (reading, assess reading)
  let status :=
    if remaining.any (fun entry => decide (entry.2.status ≠ firstFinding.status))
    then ReadingStatus.disputed
    else firstFinding.status
  ⟨(first, firstFinding) :: remaining, status⟩

inductive StateScope where
  | covered
  | outside
  | unresolved (reason : Uncertainty)
  deriving DecidableEq, Repr

-- Dates are validated calendar dates encoded as YYYYMMDD by the caller.
inductive DateEvidence where
  | dated (yyyymmdd : Nat)
  | undated
  deriving DecidableEq, Repr

inductive HistoricalTextEvidence where
  | suppliedWordingConfirmed
  | applicabilityUnverified
  deriving DecidableEq, Repr

inductive TextVersion where
  | suppliedWording
  | earlierWordingUnavailable
  | notYetInserted
  | applicabilityUnverified
  deriving DecidableEq, Repr

def editionDate : Nat := 20260910

-- For provisions without a supplied commencement note, earlier applicability
-- of this wording requires an input. An edition does not establish later text.
def editionVersion (date : DateEvidence)
    (history : HistoricalTextEvidence) : TextVersion :=
  match date with
  | .undated => .applicabilityUnverified
  | .dated day =>
    if day = editionDate then .suppliedWording
    else if day < editionDate then
      match history with
      | .suppliedWordingConfirmed => .suppliedWording
      | .applicabilityUnverified => .applicabilityUnverified
    else .applicabilityUnverified

inductive Assessment (α : Type) where
  | assessed (value : α)
  | actorOutsideScope
  | actorUnresolved (reason : Uncertainty)
  | textUnavailable (version : TextVersion)
  deriving Repr

def withApplicableText (version : TextVersion) (actor : StateScope)
    (assess : Unit → α) : Assessment α :=
  match version with
  | .suppliedWording =>
    match actor with
    | .covered => .assessed (assess ())
    | .outside => .actorOutsideScope
    | .unresolved reason => .actorUnresolved reason
  | other => .textUnavailable other

-- ART 39 | PDF 52-53 | Six policy objectives and direction towards each; State scope, comparator evidence and evaluative criteria are inputs.
-- Operative mapping. Policy direction and evidence about the objective are
-- recorded separately. A shortfall in the objective does not establish what
-- the policy is directed towards, and a stated direction does not establish success.

inductive Adequacy39a where
  | assessed (adequate : Finding)
  | measured (meansProtectedByRight minimumAdequate : Quantity)

def Adequacy39a.check : Adequacy39a → Finding
  | .assessed adequate => adequate
  | .measured means minimum => means.atLeast minimum

structure Livelihood39a where
  citizen : Finding
  hasRightToMeansOfLivelihood : Finding
  adequacyOfMeansProtectedByRight : Adequacy39a

def objective39a (equalRightForMenAndWomen : Finding)
    (people : Review Livelihood39a) : Finding :=
  equalRightForMenAndWomen.both (people.every fun person =>
    person.citizen.implies (person.hasRightToMeansOfLivelihood.both
      person.adequacyOfMeansProtectedByRight.check))

-- Any comparative ranking must jointly assess the distribution of ownership
-- and control of community material resources under a supplied common-good
-- criterion. Larger values rank higher. The text supplies no ranking method.
inductive Distribution39b where
  | assessed (bestServesCommonGood : Finding)
  | ranked (actual : Quantity) (feasibleAlternatives : Review Quantity)

def objective39b : Distribution39b → Finding
  | .assessed best => best
  | .ranked actual alternatives => alternatives.every actual.atLeast

structure Concentration39c where
  resultsFromEconomicOperation : Finding
  harmsCommonGood : Finding

structure Economy39c where
  wealthConcentration : Concentration39c
  meansOfProductionConcentration : Concentration39c
  combinedConcentrationHarmsCommonGood : Finding

inductive Reading39c where
  | combinedConcentration
  | eitherConcentration
  deriving DecidableEq, Repr

-- The two readings attach the detriment test to combined concentration or to
-- either form independently. Each requires concentration from economic operation.
def objective39c (economy : Economy39c) : Reading39c → Finding
  | .combinedConcentration =>
    ((economy.wealthConcentration.resultsFromEconomicOperation.both
      economy.meansOfProductionConcentration.resultsFromEconomicOperation).both
      economy.combinedConcentrationHarmsCommonGood).negate
  | .eitherConcentration =>
    let wealth := economy.wealthConcentration
    let means := economy.meansOfProductionConcentration
    ((wealth.resultsFromEconomicOperation.both wealth.harmsCommonGood).either
      (means.resultsFromEconomicOperation.both means.harmsCommonGood)).negate

inductive PayEvidence39d where
  | assessed (equalPay : Finding)
  | measured (manPay womanPay : Quantity)

def PayEvidence39d.check : PayEvidence39d → Finding
  | .assessed equality => equality
  | .measured man woman => man.equalTo woman

-- The review supplies relevant cross-sex comparisons, the basis for finding
-- work equal, and comparable pay evidence.
structure WorkComparison39d where
  equalWork : Finding
  pay : PayEvidence39d

def objective39d (comparisons : Review WorkComparison39d) : Finding :=
  comparisons.every fun pair => pair.equalWork.implies pair.pay.check

structure WorkerAbuse39e where
  healthAbused : Finding
  strengthAbused : Finding

structure Avocation39e where
  citizen : Finding
  compelledByEconomicNecessity : Finding
  unsuitedToAge : Finding
  unsuitedToStrength : Finding

def objective39e (workers : Review WorkerAbuse39e)
    (tenderAgeAbused : Review Finding) (avocations : Review Avocation39e) : Finding :=
  let workerProtection := workers.every fun worker =>
    (worker.healthAbused.either worker.strengthAbused).negate
  let childProtection := tenderAgeAbused.every Finding.negate
  let avocationProtection := avocations.every fun caseFacts =>
    (caseFacts.citizen.both (caseFacts.compelledByEconomicNecessity.both
      (caseFacts.unsuitedToAge.either caseFacts.unsuitedToStrength))).negate
  (workerProtection.both childProtection).both avocationProtection

structure Development39f where
  opportunitiesForHealthyDevelopment : Finding
  facilitiesForHealthyDevelopment : Finding
  conditionsOfFreedom : Finding
  conditionsOfDignity : Finding

structure Protection39f where
  protectedAgainstExploitation : Finding
  protectedAgainstMoralAbandonment : Finding
  protectedAgainstMaterialAbandonment : Finding

def Protection39f.check (protection : Protection39f) : Finding :=
  (protection.protectedAgainstExploitation.both
    protection.protectedAgainstMoralAbandonment).both
    protection.protectedAgainstMaterialAbandonment

def objective39f (children : Review Development39f)
    (childhood youth : Review Protection39f) : Finding :=
  let development := children.every fun child =>
    (child.opportunitiesForHealthyDevelopment.both
      child.facilitiesForHealthyDevelopment).both
      (child.conditionsOfFreedom.both child.conditionsOfDignity)
  (development.both (childhood.every Protection39f.check)).both
    (youth.every Protection39f.check)

-- Amendment history. The page 53 footnote records substitution of clause (f)
-- by the Forty-second Amendment Act, 1976, section 7, effective 3 January 1977.
-- The earlier wording is absent. The supplied pages contain no judicial note.
def version39f : DateEvidence → TextVersion
  | .undated => .applicabilityUnverified
  | .dated day =>
    if day < 19770103 then .earlierWordingUnavailable
    else if day ≤ editionDate then .suppliedWording
    else .applicabilityUnverified

structure PolicyObjective39 (α : Type) where
  policyDirectedTowardsObjective : Finding
  objective : α
  deriving Repr

structure Article39Evidence where
  directionA : Finding
  directionB : Finding
  directionC : Finding
  directionD : Finding
  directionE : Finding
  directionF : Finding
  equalLivelihoodRightForMenAndWomen : Finding
  livelihood : Review Livelihood39a
  distribution : Distribution39b
  economy : Economy39c
  payComparisons : Review WorkComparison39d
  workers : Review WorkerAbuse39e
  tenderAgeAbused : Review Finding
  avocations : Review Avocation39e
  children : Review Development39f
  childhoodProtection : Review Protection39f
  youthProtection : Review Protection39f

structure Article39Result where
  a : Assessment (PolicyObjective39 Finding)
  b : Assessment (PolicyObjective39 Finding)
  c : Assessment (PolicyObjective39 (ReadingResults Reading39c))
  d : Assessment (PolicyObjective39 Finding)
  e : Assessment (PolicyObjective39 Finding)
  f : Assessment (PolicyObjective39 Finding)
  deriving Repr

def assess39 (date : DateEvidence) (history : HistoricalTextEvidence)
    (actor : StateScope) (facts : Article39Evidence) : Article39Result :=
  let version := editionVersion date history
  { a := withApplicableText version actor fun _ =>
      ⟨facts.directionA, objective39a facts.equalLivelihoodRightForMenAndWomen facts.livelihood⟩
    b := withApplicableText version actor fun _ =>
      ⟨facts.directionB, objective39b facts.distribution⟩
    c := withApplicableText version actor fun _ =>
      ⟨facts.directionC,
        compareReadings .combinedConcentration [.eitherConcentration] (objective39c facts.economy)⟩
    d := withApplicableText version actor fun _ =>
      ⟨facts.directionD, objective39d facts.payComparisons⟩
    e := withApplicableText version actor fun _ =>
      ⟨facts.directionE, objective39e facts.workers facts.tenderAgeAbused facts.avocations⟩
    f := withApplicableText (version39f date) actor fun _ =>
      ⟨facts.directionF,
        objective39f facts.children facts.childhoodProtection facts.youthProtection⟩ }

example :
    let minimum : Quantity := .bounded ⟨10, 10, by decide⟩
    let straddles : Quantity := .bounded ⟨9, 10, by decide⟩
    let meets : Quantity := .bounded ⟨10, 11, by decide⟩
    let below : Quantity := .bounded ⟨8, 9, by decide⟩
    (Adequacy39a.measured straddles minimum).check = .imprecise ∧
    (Adequacy39a.measured meets minimum).check = .yes ∧
    (Adequacy39a.measured below minimum).check = .no := by decide

example :
    let economy : Economy39c := ⟨⟨.yes, .yes⟩, ⟨.no, .no⟩, .no⟩
    let result := compareReadings Reading39c.combinedConcentration
      [.eitherConcentration] (objective39c economy)
    result.alternatives = [(.combinedConcentration, .yes), (.eitherConcentration, .no)] ∧
    result.status = .disputed := by decide

example :
    let man : Quantity := .bounded ⟨10, 11, by decide⟩
    let touching : Quantity := .bounded ⟨11, 12, by decide⟩
    let separate : Quantity := .bounded ⟨12, 13, by decide⟩
    objective39d ⟨[⟨.yes, .measured man touching⟩], .complete⟩ = .imprecise ∧
    objective39d ⟨[⟨.yes, .measured man separate⟩], .complete⟩ = .no ∧
    objective39d ⟨[⟨.no, .measured man separate⟩], .complete⟩ = .yes := by decide

example :
    objective39e ⟨[], .complete⟩ ⟨[], .complete⟩
      ⟨[⟨.yes, .yes, .no, .yes⟩], .complete⟩ = .no ∧
    objective39e ⟨[], .complete⟩ ⟨[], .complete⟩
      ⟨[⟨.yes, .gap, .no, .yes⟩], .complete⟩ = .gap ∧
    version39f (.dated 19770102) = .earlierWordingUnavailable ∧
    version39f (.dated 19770103) = .suppliedWording := by decide

-- ART 39A | PDF 53 | Equal opportunity in the legal system and free legal aid; suitability, coverage and causal evidence are inputs.
-- Operative mapping. Aid may be provided through any of the stated routes.
-- The causal findings concern denial because of a disability. A disability
-- and a denial occurring together do not establish that causal link.

inductive AidRoute39A where
  | legislation (suitable : Finding)
  | scheme (suitable : Finding)
  | otherWay

structure AidProvision39A where
  route : AidRoute39A
  providesLegalAid : Finding
  freeOfCharge : Finding

def AidProvision39A.check (provision : AidProvision39A) : Finding :=
  let routeSatisfied :=
    match provision.route with
    | .legislation suitable => suitable
    | .scheme suitable => suitable
    | .otherWay => Finding.yes
  routeSatisfied.both (provision.providesLegalAid.both provision.freeOfCharge)

structure JusticeOpportunity39A where
  citizen : Finding
  deniedBecauseOfEconomicDisability : Finding
  deniedBecauseOfOtherDisability : Finding

def JusticeOpportunity39A.check (caseFacts : JusticeOpportunity39A) : Finding :=
  caseFacts.citizen.implies
    (caseFacts.deniedBecauseOfEconomicDisability.either
      caseFacts.deniedBecauseOfOtherDisability).negate

structure Article39AEvidence where
  legalSystemPromotesJustice : Finding
  equalOpportunityBasis : Finding
  aidProvisions : Review AidProvision39A
  justiceOpportunities : Review JusticeOpportunity39A

structure Article39AResult where
  justiceOnEqualOpportunityBasis : Finding
  freeLegalAidProvided : Finding
  protectedAgainstDisabilityBasedDenial : Finding
  deriving Repr

def Article39AResult.overall (result : Article39AResult) : Finding :=
  (result.justiceOnEqualOpportunityBasis.both result.freeLegalAidProvided).both
    result.protectedAgainstDisabilityBasedDenial

-- Amendment history. The page 53 footnote records insertion by the
-- Forty-second Amendment Act, 1976, section 8, effective 3 January 1977.
-- The supplied page contains no judicial note.
def version39A (date : DateEvidence) : TextVersion :=
  match version39f date with
  | .earlierWordingUnavailable => .notYetInserted
  | version => version

def assess39A (date : DateEvidence) (actor : StateScope)
    (facts : Article39AEvidence) : Assessment Article39AResult :=
  withApplicableText (version39A date) actor fun _ =>
    ⟨facts.legalSystemPromotesJustice.both facts.equalOpportunityBasis,
      facts.aidProvisions.anyFinding AidProvision39A.check,
      facts.justiceOpportunities.every JusticeOpportunity39A.check⟩

example :
    version39A (.dated 19770102) = .notYetInserted ∧
    version39A (.dated 19770103) = .suppliedWording ∧
    version39A (.dated 20260911) = .applicabilityUnverified := by decide

example :
    let routes : Review AidProvision39A :=
      ⟨[⟨.scheme .pending, .yes, .yes⟩, ⟨.otherWay, .yes, .no⟩], .complete⟩
    routes.anyFinding AidProvision39A.check = .pending ∧
    JusticeOpportunity39A.check ⟨.yes, .no, .gap⟩ = .gap ∧
    JusticeOpportunity39A.check ⟨.yes, .no, .yes⟩ = .no ∧
    JusticeOpportunity39A.check ⟨.yes, .no, .no⟩ = .yes := by decide

-- ART 40 | PDF 53 | Steps to organise village panchayats and endow them for self-government; necessary powers and authority require assessment.
-- Operative mapping. Requirements depend on what enables the panchayat to
-- function as a unit of self-government. The text gives no list of grants or
-- completion date. Actual functioning can inform necessity without serving
-- as a substitute for evidence of steps or conferral.
-- Amendment history and judicial notes. None are supplied for this article.

inductive EndowmentKind40 where
  | power
  | authority
  deriving DecidableEq, Repr

structure Endowment40 where
  kind : EndowmentKind40
  description : String
  neededForSelfGovernment : Finding
  stepsToConfer : Finding
  conferred : Finding

structure Panchayat40 where
  organisationStepsTaken : Finding
  endowments : Review Endowment40

inductive Reading40 where
  | stepsForOrganisationAndEndowment
  | organisationStepsAndActualEndowment
  deriving DecidableEq, Repr

-- The readings differ in whether the duty to take steps also governs
-- endowment or whether necessary endowments must actually be conferred.
def endowmentCheck40 (reading : Reading40) (item : Endowment40) : Finding :=
  let action :=
    match reading with
    | .stepsForOrganisationAndEndowment => item.stepsToConfer
    | .organisationStepsAndActualEndowment => item.conferred
  item.neededForSelfGovernment.implies action

def objective40 (panchayats : Review Panchayat40) (reading : Reading40) : Finding :=
  panchayats.every fun panchayat =>
    panchayat.organisationStepsTaken.both
      (panchayat.endowments.every (endowmentCheck40 reading))

def assess40 (date : DateEvidence) (history : HistoricalTextEvidence)
    (actor : StateScope) (panchayats : Review Panchayat40) :
    Assessment (ReadingResults Reading40) :=
  withApplicableText (editionVersion date history) actor fun _ =>
    compareReadings .stepsForOrganisationAndEndowment
      [.organisationStepsAndActualEndowment] (objective40 panchayats)

example :
    let item : Endowment40 := ⟨.power, "P", .yes, .yes, .no⟩
    let villages : Review Panchayat40 := ⟨[⟨.yes, ⟨[item], .complete⟩⟩], .complete⟩
    let readings := compareReadings Reading40.stepsForOrganisationAndEndowment
      [.organisationStepsAndActualEndowment] (objective40 villages)
    readings.alternatives =
      [(.stepsForOrganisationAndEndowment, .yes), (.organisationStepsAndActualEndowment, .no)] ∧
    readings.status = .disputed ∧
    endowmentCheck40 .organisationStepsAndActualEndowment
      { item with neededForSelfGovernment := .pending } = .pending ∧
    endowmentCheck40 .organisationStepsAndActualEndowment
      { item with neededForSelfGovernment := .no } = .yes := by decide

-- Incomplete evidence can disprove a universal claim, but an empty open review
-- cannot establish a clean record or the existence of aid.
example :
    let openScope : Coverage := .openReview { missingFacts := true }
    (Review.every ⟨[], openScope⟩ id) = .gap ∧
    (Review.every ⟨[Finding.no], openScope⟩ id) = .no ∧
    (Review.anyFinding (α := AidProvision39A) ⟨[], openScope⟩
      AidProvision39A.check) = .gap ∧
    (Review.anyFinding ⟨[⟨AidRoute39A.otherWay, .yes, .yes⟩], openScope⟩
      AidProvision39A.check) = .yes := by decide

end IndianConstitution.DirectivePrinciplesPolicyAndPanchayats
