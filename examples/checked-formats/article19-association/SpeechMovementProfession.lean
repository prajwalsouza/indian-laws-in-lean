import Lean

namespace IndianConstitution.SpeechMovementProfession

inductive Uncertainty where
  | evidenceGap
  | dateInterval
  | semanticGap
  | authorityPending
  | sourceGap
  deriving DecidableEq, Repr

inductive Finding where
  | yes
  | no
  | unknown (reasons : List Uncertainty)
  deriving DecidableEq, Repr

namespace Finding

def missing : Finding := .unknown [.evidenceGap]

def both : Finding → Finding → Finding
  | .no, _ | _, .no => .no
  | .yes, b => b
  | a, .yes => a
  | .unknown a, .unknown b => .unknown (a ++ b)

def either : Finding → Finding → Finding
  | .yes, _ | _, .yes => .yes
  | .no, b => b
  | a, .no => a
  | .unknown a, .unknown b => .unknown (a ++ b)

def negated : Finding → Finding
  | .yes => .no
  | .no => .yes
  | .unknown reasons => .unknown reasons

-- Use a rule from the extract only when its temporal coverage is established.
def requiresText (coverage result : Finding) : Finding :=
  match coverage with
  | .yes => result
  | .no => .unknown [.sourceGap]
  | .unknown reasons => .unknown (reasons ++ [.sourceGap])

end Finding

-- The caller supplies valid calendar days encoded YYYYMMDD.
-- Both bounds are inclusive. An absent interval represents missing evidence.
structure DateBounds where
  earliest : Nat
  latest : Nat
  ordered : earliest ≤ latest

def DateBounds.exact (day : Nat) : DateBounds :=
  ⟨day, day, Nat.le_refl day⟩

def DateBounds.fromDay (days : DateBounds) (first : Nat) : Finding :=
  if first ≤ days.earliest then .yes
  else if days.latest < first then .no
  else .unknown [.dateInterval]

def DateBounds.throughDay (days : DateBounds) (last : Nat) : Finding :=
  if days.latest ≤ last then .yes
  else if last < days.earliest then .no
  else .unknown [.dateInterval]

-- ART 19 | PDF 40, 41, 42 | Citizens' freedoms and law savings. Depends on date, citizenship, the exercise, the law's authority, and findings about the restriction.

-- Amendment history, recorded separately from the operative rules.
-- The First Amendment substituted (2) with retrospective effect. Its
-- footnote leaves the exact reach and superseded wording unspecified.
-- The substitution in (6) took effect on 1951-06-18.
-- Sovereignty and integrity entered (2)–(4) on 1963-10-05.
-- On 1979-06-20 the conjunction after (e) was inserted, (f) was omitted,
-- and the reference in (5) changed from (d), (e), (f) to (d), (e).
-- Co-operative societies entered (1)(c) on 2012-02-08.
-- The supplied pages contain no judicial notes. The two readings of (6)
-- below are textual alternatives.

inductive Activity where
  | speech | expression
  | assembly
  | formAssociation | formUnion | formCooperativeSociety
  | move | reside | settle
  | formerSubclauseF
  | practiseProfession | carryOnOccupation | carryOnTrade | carryOnBusiness
  deriving DecidableEq, Repr

structure Claim where
  activity : Activity
  date : Option DateBounds := none
  articleInForce : Finding := Finding.missing
  citizen : Finding := Finding.missing
  peaceable : Finding := Finding.missing
  unarmed : Finding := Finding.missing
  inIndia : Finding := Finding.missing
  -- For candidate dates before 1951-06-18, whether the substituted (2)
  -- reaches those dates. Supply an unknown if coverage varies within them.
  retrospectiveSpeechCoverage : Finding := .unknown [.sourceGap]

def Claim.fromDay (claim : Claim) (first : Nat) : Finding :=
  match claim.date with
  | some days => days.fromDay first
  | none => Finding.missing

def Claim.withinEdition (claim : Claim) : Finding :=
  match claim.date with
  | some days => days.throughDay 20260910
  | none => Finding.missing

-- (1)(a)–(g). The exercise identifies the claimed freedom. The assembly
-- conditions are cumulative. Movement, residence and settlement use the
-- territorial finding. The text of former (f) is unavailable.
def exerciseCovered (claim : Claim) : Finding :=
  match claim.activity with
  | .assembly => claim.peaceable.both claim.unarmed
  | .move | .reside | .settle => claim.inIndia
  | .formCooperativeSociety => claim.fromDay 20120208
  | .formerSubclauseF =>
      match claim.fromDay 19790620 with
      | .yes => .no
      | .no => .unknown [.sourceGap]
      | .unknown reasons => .unknown (reasons ++ [.sourceGap])
  | _ => .yes

def rightUnder19 (claim : Claim) : Finding :=
  claim.articleInForce.both
    (claim.citizen.both (claim.withinEdition.requiresText (exerciseCovered claim)))

inductive Ground where
  | sovereigntyAndIntegrity
  | stateSecurity | friendlyForeignRelations | publicOrder | decency | morality
  | contemptOfCourt | defamation | incitementToOffence
  | generalPublic | protectionOfScheduledTribeInterests
  deriving DecidableEq, Repr

inductive LawRoute where
  | existing (qualifiesForOperation : Finding)
  | making (byState : Finding)
  | other
  | unidentified
  deriving DecidableEq, Repr

def LawRoute.eligible : LawRoute → Finding
  | .existing qualifies => qualifies
  | .making byState => byState
  | .other => .no
  | .unidentified => Finding.missing

inductive QualificationKind where
  | professional | technical | both | other
  deriving DecidableEq, Repr

structure QualificationProvision where
  relates : Finding := Finding.missing
  kind : Option QualificationKind := none
  necessary : Finding := Finding.missing

def QualificationProvision.qualifies (q : QualificationProvision) : Finding :=
  let namedKind :=
    match q.kind with
    | some .professional | some .technical | some .both => Finding.yes
    | some .other => Finding.no
    | none => Finding.missing
  q.relates.both (namedKind.both q.necessary)

inductive Operator where
  | state
  | corporation (ownedByState controlledByState : Finding)
  | other
  | unidentified
  deriving DecidableEq, Repr

def Operator.qualifies : Operator → Finding
  | .state => .yes
  | .corporation owned controlled => owned.either controlled
  | .other => .no
  | .unidentified => Finding.missing

inductive Undertaking where
  | trade | business | industry | service | other
  deriving DecidableEq, Repr

inductive CitizenExclusion where
  | noExclusion | partialExclusion | completeExclusion
  deriving DecidableEq, Repr

structure StateOperationProvision where
  relates : Finding := Finding.missing
  operatorKind : Operator := .unidentified
  undertaking : Option Undertaking := none
  exclusion : Option CitizenExclusion := none

def StateOperationProvision.qualifies (p : StateOperationProvision) : Finding :=
  let namedUndertaking :=
    match p.undertaking with
    | some .trade | some .business | some .industry | some .service => Finding.yes
    | some .other => Finding.no
    | none => Finding.missing
  -- (6)(ii) covers all extents of exclusion, so missing extent is immaterial.
  p.relates.both (p.operatorKind.qualifies.both namedUndertaking)

-- Assess the law to the extent it burdens the specified exercise. Each
-- nexus finding uses the connection required by that clause. In (2),
-- contempt, defamation and incitement use the relation-to wording. In (5),
-- the Scheduled Tribe ground calls for a protective purpose.
-- Reasonableness, necessity and nexus are findings supplied by the caller.
-- A pending competent determination can be recorded as authorityPending.
-- Semantic gaps concern unresolved meaning. Evidence gaps concern missing
-- facts. Competing rules with distinct outcomes are represented by Readings.
structure Provision where
  route : LawRoute := .unidentified
  burdensExercise : Finding := Finding.missing
  reasonable : Finding := Finding.missing
  nexus : Ground → Finding := fun _ => Finding.missing
  qualification : QualificationProvision := {}
  stateOperation : StateOperationProvision := {}

def anyGround (law : Provision) (grounds : List Ground) : Finding :=
  grounds.foldr (fun ground answer => (law.nexus ground).either answer) .no

def sovereigntyGround (claim : Claim) (law : Provision) : Finding :=
  (claim.fromDay 19631005).both (law.nexus .sovereigntyAndIntegrity)

def reasonableRestriction (law : Provision) (ground : Finding) : Finding :=
  law.reasonable.both ground

-- (2)–(5) and the general saving in (6). The earlier reference in (5)
-- also reached former (f). Whether an exercise fell within (f) remains
-- a separate question because its wording is missing.
def ordinarySaving (claim : Claim) (law : Provision) : Finding :=
  match claim.activity with
  | .speech | .expression =>
      let grounds := anyGround law
        [.stateSecurity, .friendlyForeignRelations, .publicOrder, .decency, .morality,
         .contemptOfCourt, .defamation, .incitementToOffence]
      let coverage := (claim.fromDay 19510618).either claim.retrospectiveSpeechCoverage
      coverage.requiresText
        (reasonableRestriction law (grounds.either (sovereigntyGround claim law)))
  | .assembly =>
      reasonableRestriction law
        ((law.nexus .publicOrder).either (sovereigntyGround claim law))
  | .formAssociation | .formUnion | .formCooperativeSociety =>
      reasonableRestriction law
        ((anyGround law [.publicOrder, .morality]).either (sovereigntyGround claim law))
  | .move | .reside | .settle =>
      reasonableRestriction law
        (anyGround law [.generalPublic, .protectionOfScheduledTribeInterests])
  | .formerSubclauseF => .unknown [.sourceGap] -- The earlier savings wording is outside this documentary check.
  | .practiseProfession | .carryOnOccupation | .carryOnTrade | .carryOnBusiness =>
      reasonableRestriction law (law.nexus .generalPublic)

inductive ReadingStatus where
  | yes | no | unresolved | disputed
  deriving DecidableEq, Repr

structure Readings where
  independentSpecialSavings : Finding
  specialSavingsWithinGeneralRule : Finding
  deriving DecidableEq, Repr

-- A resolved verdict on only one reading is also reading-dependent.
-- When both readings are unknown, the findings retain their own reasons.
def Readings.status (readings : Readings) : ReadingStatus :=
  match readings.independentSpecialSavings, readings.specialSavingsWithinGeneralRule with
  | .yes, .yes => .yes
  | .no, .no => .no
  | .unknown _, .unknown _ => .unresolved
  | _, _ => .disputed

def Readings.map (f : Finding → Finding) (readings : Readings) : Readings :=
  ⟨f readings.independentSpecialSavings, f readings.specialSavingsWithinGeneralRule⟩

-- (6)(i)–(ii). The repeated saving formula supports independent savings
-- for qualifications and State operations. Reading “in particular” as
-- introducing instances of the general saving keeps its reasonableness
-- and public-interest requirements. In that reading the general test
-- suffices because the listed instances add no independent route.
def substantiveSavings (claim : Claim) (law : Provision) : Readings :=
  let ordinary := ordinarySaving claim law
  match claim.activity with
  | .practiseProfession | .carryOnOccupation | .carryOnTrade | .carryOnBusiness =>
      let special := (claim.fromDay 19510618).requiresText
        (law.qualification.qualifies.either law.stateOperation.qualifies)
      ⟨ordinary.either special, ordinary⟩
  | _ => ⟨ordinary, ordinary⟩

structure Assessment where
  right : Finding
  savings : Readings
  article19Bar : Readings
  deriving DecidableEq, Repr

-- Savings report the law's route and clause tests for the specified
-- exercise category. A bar also requires a covered exercise by a citizen
-- and a burden on that exercise. This conclusion is specific to Article 19.
def assess (claim : Claim) (law : Provision) : Assessment :=
  let right := rightUnder19 claim
  let savings := (substantiveSavings claim law).map fun saving =>
    claim.articleInForce.both
      (law.route.eligible.both (claim.withinEdition.requiresText saving))
  let burdenOnRight := right.both law.burdensExercise
  ⟨right, savings, savings.map (fun saving => burdenOnRight.both saving.negated)⟩

private def atDate (activity : Activity) (day : Nat := 20260910) : Claim :=
  { activity := activity, date := some (DateBounds.exact day)
    articleInForce := .yes, citizen := .yes }

private def restrictionOn (ground : Ground) : Provision :=
  { route := .making .yes, burdensExercise := .yes, reasonable := .yes
    nexus := fun candidate => if candidate = ground then .yes else .no
    qualification := { relates := .no }
    stateOperation := { relates := .no } }

example :
    rightUnder19 (atDate .formCooperativeSociety 20120207) = .no ∧
    rightUnder19 (atDate .formCooperativeSociety 20120208) = .yes ∧
    rightUnder19
      { (atDate .formCooperativeSociety) with
        date := some ⟨20120207, 20120208, by decide⟩ } = .unknown [.dateInterval] := by
  decide

example :
    rightUnder19 { (atDate .assembly) with peaceable := .yes, unarmed := .no } = .no ∧
    rightUnder19 { (atDate .assembly) with peaceable := .yes } = Finding.missing ∧
    rightUnder19 { (atDate .move) with inIndia := .no } = .no ∧
    rightUnder19 (atDate .formerSubclauseF 19790619) = .unknown [.sourceGap] ∧
    rightUnder19 (atDate .formerSubclauseF 19790620) = .no := by
  decide

example :
    (assess (atDate .speech) (restrictionOn .generalPublic)).article19Bar.status = .yes ∧
    (assess (atDate .speech) (restrictionOn .defamation)).article19Bar.status = .no ∧
    (assess (atDate .speech 19510617) (restrictionOn .defamation)).savings.status =
      .unresolved ∧
    (assess { (atDate .speech 19510617) with retrospectiveSpeechCoverage := .yes }
      (restrictionOn .defamation)).savings.status = .yes := by
  decide

example :
    (assess (atDate .formUnion 19631004)
      (restrictionOn .sovereigntyAndIntegrity)).savings.status = .no ∧
    (assess (atDate .formUnion 19631005)
      (restrictionOn .sovereigntyAndIntegrity)).savings.status = .yes ∧
    (assess { (atDate .formUnion) with
      date := some ⟨19631004, 19631005, by decide⟩ }
      (restrictionOn .sovereigntyAndIntegrity)).savings.independentSpecialSavings =
        .unknown [.dateInterval] := by
  decide

example :
    (assess (atDate .assembly) (restrictionOn .morality)).savings.status = .no ∧
    (assess (atDate .formAssociation) (restrictionOn .morality)).savings.status = .yes ∧
    (assess { (atDate .settle) with inIndia := .yes }
      { (restrictionOn .protectionOfScheduledTribeInterests) with
        route := .existing .yes }).article19Bar.status = .no ∧
    (assess (atDate .speech)
      { (restrictionOn .publicOrder) with route := .making .no }).article19Bar.status =
      .yes ∧
    (assess (atDate .speech)
      { (restrictionOn .publicOrder) with
        reasonable := .unknown [.authorityPending] }).savings.independentSpecialSavings =
      .unknown [.authorityPending] := by
  decide

private def licensing (necessary : Finding) : Provision :=
  { (restrictionOn .publicOrder) with
    qualification := { relates := .yes, kind := some .technical, necessary := necessary } }

example :
    (assess (atDate .practiseProfession) (licensing .yes)).savings = ⟨.yes, .no⟩ ∧
    (assess (atDate .practiseProfession) (licensing .yes)).article19Bar.status = .disputed ∧
    (assess (atDate .practiseProfession) (licensing .no)).article19Bar.status = .yes ∧
    (assess (atDate .practiseProfession) (licensing Finding.missing)).savings =
      ⟨Finding.missing, .no⟩ := by
  decide

private def serviceProvision (operatorKind : Operator) (extent : Option CitizenExclusion) :
    Provision :=
  { (restrictionOn .generalPublic) with
    reasonable := .no
    stateOperation :=
      { relates := .yes, operatorKind := operatorKind,
        undertaking := some .service, exclusion := extent } }

example :
    (assess (atDate .carryOnBusiness)
      (serviceProvision (.corporation .no .yes) (some .partialExclusion))).savings.status =
      .disputed ∧
    (assess (atDate .carryOnBusiness)
      (serviceProvision .state none)).savings.independentSpecialSavings = .yes ∧
    (assess (atDate .carryOnBusiness)
      (serviceProvision (.corporation .no .no) (some .completeExclusion))).savings.status =
      .no ∧
    (assess (atDate .carryOnBusiness)
      (serviceProvision (.corporation .no Finding.missing) (some .noExclusion))).savings =
      ⟨Finding.missing, .no⟩ := by
  decide

end IndianConstitution.SpeechMovementProfession
