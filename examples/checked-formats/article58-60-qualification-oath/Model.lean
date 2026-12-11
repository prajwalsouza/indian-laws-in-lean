import Lean

namespace IndianConstitution.PresidencyB

/-
The source is the supplied official PDF, physical pages 58–60. Article
comments identify the operative text and distinguish any source notes.

Instants are externally ordered event positions. They can distinguish events
on the same calendar day. Supply `.unknown` when the required ordering cannot
be established. The model does not convert dates into anniversaries.
-/

abbrev Instant := Nat

inductive Finding where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

namespace Finding

def both : Finding → Finding → Finding
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def either : Finding → Finding → Finding
  | .yes, _ | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

def negate : Finding → Finding
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

def ofBool : Bool → Finding
  | true => .yes
  | false => .no

/-- An incomplete inventory cannot establish the absence of a match. -/
def any (test : α → Finding) (complete : Finding) : List α → Finding
  | [] => if complete = .yes then .no else .unknown
  | item :: rest => (test item).either (any test complete rest)

end Finding

inductive Moment where
  | known (time : Instant)
  | absent
  | unknown
  deriving DecidableEq, Repr

def Moment.byTime (event : Moment) (query : Instant) : Finding :=
  match event with
  | .known time => Finding.ofBool (decide (time ≤ query))
  | .absent => .no
  | .unknown => .unknown

-- ART 58 | PDF 59 | Election qualifications and office-of-profit exceptions; citizenship, House qualification, profit and governmental control are inputs.
namespace Art58

inductive Government where
  | india
  | state (stateId : Nat)
  deriving DecidableEq, Repr

inductive OfficeAuthority where
  | government (government : Government)
  | localAuthority (controlledByCoveredGovernment : Finding)
  | otherAuthority (controlledByCoveredGovernment : Finding)
  | outsideCoveredAuthorities
  | unresolved
  deriving DecidableEq, Repr

def OfficeAuthority.covered : OfficeAuthority → Finding
  | .government _ => .yes
  | .localAuthority controlled | .otherAuthority controlled => controlled
  | .outsideCoveredAuthorities => .no
  | .unresolved => .unknown

inductive ListedRole where
  | president
  | vicePresident
  | governor (stateId : Nat)
  | unionMinister
  | stateMinister (stateId : Nat)
  deriving DecidableEq, Repr

inductive OfficeBasis where
  | solelyListedRole (role : ListedRole)
  | independentlyHeld
  | unresolved
  deriving DecidableEq, Repr

def OfficeBasis.countedUnderExplanation : OfficeBasis → Finding
  | .solelyListedRole _ => .no
  | .independentlyHeld => .yes
  | .unresolved => .unknown

structure OfficeHolding where
  held : Finding
  ofProfit : Finding
  authority : OfficeAuthority
  basis : OfficeBasis
  deriving Repr

/-
Clause (2) and Explanation. Each record describes a potentially disqualifying
holding at the assessment instant. A listed role by itself is excluded.
Any distinct office of profit is assessed on its own facts.
-/
def OfficeHolding.disqualifies (office : OfficeHolding) : Finding :=
  office.held.both
    (office.ofProfit.both
      (office.authority.covered.both office.basis.countedUnderExplanation))

structure ElectionFacts where
  citizenOfIndia : Finding
  completedYears : Option Nat
  qualifiedForHouseOfPeople : Finding
  offices : List OfficeHolding
  officeInventoryComplete : Finding
  deriving Repr

def ElectionFacts.ageSatisfied (facts : ElectionFacts) : Finding :=
  match facts.completedYears with
  | none => .unknown
  | some years => Finding.ofBool (decide (35 ≤ years))

/-
Clause (1) supplies three cumulative conditions, including completed age
at the assessment instant. The applicable electoral assessment date and
the legal tests behind citizenship and House qualification are inputs.
The result is confined to the qualifications and bar in Art 58.
-/
def ElectionFacts.eligibleUnderArticle (facts : ElectionFacts) : Finding :=
  facts.citizenOfIndia.both
    (facts.ageSatisfied.both
      (facts.qualifiedForHouseOfPeople.both
        (Finding.any OfficeHolding.disqualifies
          facts.officeInventoryComplete facts.offices).negate))

-- History only. The Seventh Amendment removed the Rajpramukh and Uparajpramukh references, effective 1 November 1956.
-- No judicial note is supplied for Art 58.

private def qualifiedAt35 : ElectionFacts :=
  ⟨.yes, some 35, .yes, [], .yes⟩

theorem «example» :
    qualifiedAt35.eligibleUnderArticle = .yes ∧
    ({ qualifiedAt35 with completedYears := some 34 }).eligibleUnderArticle = .no ∧
    ({ qualifiedAt35 with completedYears := none }).eligibleUnderArticle = .unknown ∧
    ({ qualifiedAt35 with qualifiedForHouseOfPeople := .no }).eligibleUnderArticle =
      .no := by
  decide

private def governorRole : OfficeHolding :=
  ⟨.yes, .yes, .government (.state 1), .solelyListedRole (.governor 1)⟩

private def localOffice : OfficeHolding :=
  ⟨.yes, .yes, .localAuthority .yes, .independentlyHeld⟩

example :
    ({ qualifiedAt35 with offices := [governorRole] }).eligibleUnderArticle = .yes ∧
    ({ qualifiedAt35 with offices := [governorRole, localOffice] }).eligibleUnderArticle =
      .no ∧
    ({ qualifiedAt35 with offices :=
      [{ localOffice with authority := .localAuthority .unknown }] }).eligibleUnderArticle =
      .unknown ∧
    ({ qualifiedAt35 with officeInventoryComplete := .unknown }).eligibleUnderArticle =
      .unknown := by
  decide

end Art58

-- ART 60 | PDF 59–60 | Pre-entry oath or affirmation, witnesses and prescribed form; authority, judicial availability and wording conformity are externally established.
namespace Art60

inductive Capacity where
  | president
  | actingAsPresident
  | dischargingPresidentialFunctions
  deriving DecidableEq, Repr

inductive ExecutionPledge where
  | executePresidentialOffice
  | dischargePresidentialFunctions
  deriving DecidableEq, Repr

inductive Opening where
  | oathInNameOfGod
  | solemnAffirmation
  | other
  deriving DecidableEq, Repr

structure Declaration where
  namedDeclarant : Option Nat
  opening : Option Opening
  executionPledge : Option ExecutionPledge
  faithfulPerformance : Finding
  constitutionAndLawToBestAbility : Finding
  serviceAndWellBeingOfPeopleOfIndia : Finding
  prescribedWordingConforms : Finding
  deriving Repr

def Capacity.requiredExecutionPledge : Capacity → ExecutionPledge
  | .president => .executePresidentialOffice
  | .actingAsPresident | .dischargingPresidentialFunctions =>
      .dischargePresidentialFunctions

def matchesKnown [DecidableEq α] (actual : Option α) (expected : α) : Finding :=
  match actual with
  | none => .unknown
  | some value => Finding.ofBool (decide (value = expected))

/-
The form on physical page 60 supplies the two openings, the alternative
execution clauses and the common commitments. The constitutional-and-law
finding covers preservation, protection and defence to the declarant's
best ability. Acting and discharging-functions capacities use the functions
clause. Exact conformity with the applicable form, including its reference
to India, is a supplied finding about the words used.
-/
def Declaration.conforms (declaration : Declaration) (personId : Nat)
    (capacity : Capacity) : Finding :=
  let openingConforms :=
    match declaration.opening with
    | some .oathInNameOfGod | some .solemnAffirmation => Finding.yes
    | some .other => Finding.no
    | none => Finding.unknown
  (matchesKnown declaration.namedDeclarant personId).both
    (openingConforms.both
      ((matchesKnown declaration.executionPledge capacity.requiredExecutionPledge).both
        (declaration.faithfulPerformance.both
          (declaration.constitutionAndLawToBestAbility.both
            (declaration.serviceAndWellBeingOfPeopleOfIndia.both
              declaration.prescribedWordingConforms)))))

inductive Witness where
  | chiefJusticeOfIndia
  | supremeCourtJudge (judgeId : Nat)
  | other
  deriving DecidableEq, Repr

inductive AvailableJudge where
  | identified (judgeId : Nat)
  | noneAvailable
  | unknown
  deriving DecidableEq, Repr

structure WitnessFacts where
  witness : Option Witness
  presenceAttested : Finding
  chiefJusticeAbsent : Finding
  seniorMostJudgeAvailable : AvailableJudge
  deriving Repr

/-
The offices recorded for witnesses are authoritative classifications at
the act in question. The Supreme Court judge alternative requires the
Chief Justice's absence and a determination of the senior-most available
judge. Availability and seniority are supplied for that occasion.
-/
def WitnessFacts.authorizedPresence (facts : WitnessFacts) : Finding :=
  let authority :=
    match facts.witness with
    | none => Finding.unknown
    | some .other => Finding.no
    | some .chiefJusticeOfIndia => facts.chiefJusticeAbsent.negate
    | some (.supremeCourtJudge judgeId) =>
        let seniorMost :=
          match facts.seniorMostJudgeAvailable with
          | .identified seniorId => Finding.ofBool (decide (judgeId = seniorId))
          | .noneAvailable => Finding.no
          | .unknown => Finding.unknown
        facts.chiefJusticeAbsent.both seniorMost
  facts.presenceAttested.both authority

structure WitnessedAct where
  time : Moment
  witnessing : WitnessFacts
  deriving Repr

structure Ceremony where
  personId : Nat
  capacity : Capacity
  entry : Moment
  declaration : Declaration
  made : WitnessedAct
  subscribed : WitnessedAct
  sameDeclaration : Finding
  deriving Repr

def WitnessedAct.beforeEntry (act : WitnessedAct) (entry : Moment) : Finding :=
  match act.time, entry with
  | .absent, _ => .no
  | .known actTime, .known entryTime => Finding.ofBool (decide (actTime < entryTime))
  | _, _ => .unknown

/-
Both acts must precede entry. The witness condition is checked for each
act, even when they share an instant. `sameDeclaration` establishes that
the person made and subscribed the declaration described by the record.
For a planned entry, this function assesses compliance at the proposed
instant. It assigns no consequence to a deficient ceremony.
-/
def Ceremony.complies (ceremony : Ceremony) : Finding :=
  (ceremony.declaration.conforms ceremony.personId ceremony.capacity).both
    (ceremony.sameDeclaration.both
      ((ceremony.made.beforeEntry ceremony.entry).both
        (ceremony.made.witnessing.authorizedPresence.both
          ((ceremony.subscribed.beforeEntry ceremony.entry).both
            ceremony.subscribed.witnessing.authorizedPresence))))

-- No history or judicial note is supplied for Art 60.

private def chiefJusticeWitness : WitnessFacts :=
  ⟨some .chiefJusticeOfIndia, .yes, .no, .unknown⟩

private def sampleCeremony : Ceremony :=
  ⟨7, .president, .known 20,
    ⟨some 7, some .solemnAffirmation, some .executePresidentialOffice,
      .yes, .yes, .yes, .yes⟩,
    ⟨.known 18, chiefJusticeWitness⟩,
    ⟨.known 19, chiefJusticeWitness⟩,
    .yes⟩

theorem «example» :
    sampleCeremony.complies = .yes ∧
    ({ sampleCeremony with entry := .known 19 }).complies = .no ∧
    ({ sampleCeremony with capacity := .actingAsPresident }).complies = .no ∧
    ({ sampleCeremony with subscribed := ⟨.absent, chiefJusticeWitness⟩ }).complies =
      .no := by
  decide

private def substituteWitness : WitnessFacts :=
  ⟨some (.supremeCourtJudge 4), .yes, .yes, .identified 4⟩

example :
    substituteWitness.authorizedPresence = .yes ∧
    ({ substituteWitness with chiefJusticeAbsent := .no }).authorizedPresence = .no ∧
    ({ substituteWitness with seniorMostJudgeAvailable := .identified 3 }).authorizedPresence =
      .no ∧
    ({ substituteWitness with seniorMostJudgeAvailable := .unknown }).authorizedPresence =
      .unknown := by
  decide

end Art60

end IndianConstitution.PresidencyB
