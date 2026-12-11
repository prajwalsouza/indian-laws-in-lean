import Lean

namespace IndianConstitution.PresidencyC

/-- A finding on the supplied record. An unresolved finding can represent either
    missing facts or an unsettled interpretation. -/
inductive Finding where
  | yes
  | no
  | unresolved
  deriving DecidableEq, Repr

namespace Finding

def ofBool (value : Bool) : Finding :=
  if value then .yes else .no

def both : Finding → Finding → Finding
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unresolved

end Finding

/-- A day index and an ordering position within that day. Positions express
    chronology only. Calendar calculations are supplied separately. -/
structure Moment where
  day : Nat
  position : Nat
  deriving DecidableEq, Repr

namespace Moment

def before (first second : Moment) : Bool :=
  decide (first.day < second.day ∨
    (first.day = second.day ∧ first.position < second.position))

def atOrBefore (first second : Moment) : Bool :=
  !(before second first)

end Moment

-- ART 61 | PDF 60 | Impeachment procedure and removal; ground classification, notice-day computation, membership bases, and the effect of a rights defect require external findings.
namespace Art61

inductive House where
  | councilOfStates
  | houseOfThePeople
  deriving DecidableEq, Repr

def House.other : House → House
  | .councilOfStates => .houseOfThePeople
  | .houseOfThePeople => .councilOfStates

/-- Each tally uses the total membership applicable to its own step. The record
    supplies that denominator and counts distinct qualifying signers or votes. -/
structure MembershipTally where
  total : Nat
  count : Nat
  deriving DecidableEq, Repr

def MembershipTally.meets (tally : MembershipTally)
    (numerator denominator : Nat) : Bool :=
  decide (0 < tally.total ∧ tally.count ≤ tally.total ∧
    numerator * tally.total ≤ denominator * tally.count)

structure Notice where
  givenAt : Moment
  inWriting : Finding
  statesIntentionToMoveThisResolution : Finding
  signatures : MembershipTally
  deriving Repr

/-- One charge and its corresponding originating resolution. The ground field
    classifies the charge as brought. The investigation supplies the finding
    on whether that charge was sustained. -/
structure Preference where
  house : House
  constitutionalViolationGround : Finding
  proposalInResolution : Finding
  notice : Notice
  movedAt : Moment
  passedAt : Moment
  affirmativeVotes : MembershipTally
  deriving Repr

structure Authority where
  /-- Count the legally relevant notice days between giving notice and moving
      the resolution. `none` leaves that computation unresolved. -/
  noticeDays : Moment → Moment → Option Nat

/-- Clauses (1) and (2). The originating House can be either House. The vote
    and signature comparisons use exact integer arithmetic over total membership. -/
def validPreference (authority : Authority) (preference : Preference) : Finding :=
  let notice := preference.notice
  let enoughNotice :=
    match authority.noticeDays notice.givenAt preference.movedAt with
    | none => Finding.unresolved
    | some days => Finding.ofBool (decide (14 ≤ days))
  let chronology := Finding.ofBool
    (notice.givenAt.before preference.movedAt &&
      preference.movedAt.atOrBefore preference.passedAt)
  preference.constitutionalViolationGround
    |>.both preference.proposalInResolution
    |>.both notice.inWriting
    |>.both notice.statesIntentionToMoveThisResolution
    |>.both (Finding.ofBool (notice.signatures.meets 1 4))
    |>.both chronology
    |>.both enoughNotice
    |>.both (Finding.ofBool (preference.affirmativeVotes.meets 2 3))

inductive InvestigationMode where
  | conductedByHouse
  | causedByHouse
  deriving DecidableEq, Repr

/-- `house` is the House that conducted or caused the investigation.
    The two rights fields describe availability of the opportunities, regardless
    of whether the President exercised either right. -/
structure Investigation where
  house : House
  mode : InvestigationMode
  openedAt : Moment
  completedAt : Moment
  rightToAppear : Finding
  rightToBeRepresented : Finding
  deriving Repr

/-- Clause (3) places the duty on the other House upon valid preference. -/
inductive InvestigationDuty where
  | required (house : House)
  | triggerAbsent
  | unresolved
  deriving DecidableEq, Repr

def investigationDuty (authority : Authority) (preference : Preference) :
    InvestigationDuty :=
  match validPreference authority preference with
  | .yes => .required preference.house.other
  | .no => .triggerAbsent
  | .unresolved => .unresolved

def properInvestigation (preference : Preference)
    (investigation : Investigation) : Bool :=
  decide (investigation.house = preference.house.other) &&
    preference.passedAt.atOrBefore investigation.openedAt &&
    investigation.openedAt.atOrBefore investigation.completedAt

def investigationRights (investigation : Investigation) : Finding :=
  investigation.rightToAppear.both investigation.rightToBeRepresented

/-- The fields refer to the same charge and investigation as the proceeding.
    The causal finding records whether the resolution resulted from that
    investigation. The date alone cannot establish that relationship. -/
structure SustainingResolution where
  house : House
  passedAt : Moment
  resultedFromInvestigation : Finding
  declaresChargeSustained : Finding
  affirmativeVotes : MembershipTally
  deriving Repr

def sustainingResolutionConditions (investigation : Investigation)
    (resolution : SustainingResolution) : Finding :=
  resolution.resultedFromInvestigation
    |>.both resolution.declaresChargeSustained
    |>.both (Finding.ofBool (decide (resolution.house = investigation.house)))
    |>.both (Finding.ofBool (investigation.completedAt.atOrBefore resolution.passedAt))
    |>.both (Finding.ofBool (resolution.affirmativeVotes.meets 2 3))

inductive RemovalEffect where
  | noRemovalOnRecord
  | unresolved
  | removedOn (day : Nat)
  deriving DecidableEq, Repr

/-- Clause (4). A qualifying sustaining resolution takes effect on its passage
    date. Clause (3) supplies the investigation rights. The text leaves the
    effect of a rights defect on an otherwise qualifying resolution unresolved. -/
def removalEffect (authority : Authority) (preference : Preference)
    (investigation : Investigation) (resolution : SustainingResolution) :
    RemovalEffect :=
  let conditions := validPreference authority preference
    |>.both (Finding.ofBool (properInvestigation preference investigation))
    |>.both (sustainingResolutionConditions investigation resolution)
  match conditions, investigationRights investigation with
  | .no, _ => .noRemovalOnRecord
  | .yes, .yes => .removedOn resolution.passedAt.day
  | _, _ => .unresolved

-- Judicial notes and history (non-operative). The supplied extract gives none for Article 61.

private def testAuthority : Authority :=
  ⟨fun givenAt movedAt => some (movedAt.day - givenAt.day)⟩

private def testPreference : Preference :=
  { house := .houseOfThePeople
    constitutionalViolationGround := .yes
    proposalInResolution := .yes
    notice := ⟨⟨1, 0⟩, .yes, .yes, ⟨12, 3⟩⟩
    movedAt := ⟨15, 0⟩
    passedAt := ⟨15, 1⟩
    affirmativeVotes := ⟨12, 8⟩ }

private def testInvestigation : Investigation :=
  ⟨.councilOfStates, .causedByHouse, ⟨16, 0⟩, ⟨17, 0⟩, .yes, .yes⟩

private def testResolution : SustainingResolution :=
  ⟨.councilOfStates, ⟨17, 1⟩, .yes, .yes, ⟨12, 8⟩⟩

theorem «example» :
    investigationDuty testAuthority testPreference = .required .councilOfStates ∧
    removalEffect testAuthority testPreference testInvestigation testResolution =
      .removedOn 17 := by
  decide

example :
    validPreference testAuthority
      { testPreference with movedAt := ⟨14, 0⟩ } = .no ∧
    validPreference testAuthority
      { testPreference with notice := { testPreference.notice with signatures := ⟨13, 3⟩ } }
      = .no ∧
    validPreference testAuthority
      { testPreference with affirmativeVotes := ⟨13, 8⟩ } = .no ∧
    validPreference ⟨fun _ _ => none⟩ testPreference = .unresolved := by
  decide

example :
    removalEffect testAuthority testPreference testInvestigation
      { testResolution with affirmativeVotes := ⟨12, 7⟩ } = .noRemovalOnRecord ∧
    removalEffect testAuthority testPreference testInvestigation
      { testResolution with house := .houseOfThePeople } = .noRemovalOnRecord ∧
    removalEffect testAuthority testPreference testInvestigation
      { testResolution with passedAt := ⟨16, 1⟩ } = .noRemovalOnRecord ∧
    removalEffect testAuthority testPreference
      { testInvestigation with rightToBeRepresented := .no } testResolution =
        .unresolved := by
  decide

end Art61

-- ART 62 | PDF 60 | Election deadlines and casual-vacancy term; calendar computation, practicability, and Article 56 qualifications require external inputs.
namespace Art62

/-- An observation refers to the election event named by the rule using it.
    `absentThrough` records confirmed absence through the supplied moment. -/
inductive EventRecord where
  | occurred (whenOccurred : Moment)
  | absentThrough (observedThrough : Moment)
  | unknown
  deriving DecidableEq, Repr

/-- Clause (1). For a term-expiration vacancy the observed event is completion
    of the election. Completion must precede the expiration moment. -/
def expirationElectionTimeliness (expiresAt : Moment) : EventRecord → Finding
  | .occurred completedAt => Finding.ofBool (completedAt.before expiresAt)
  | .absentThrough observedThrough =>
      if expiresAt.atOrBefore observedThrough then .no else .unresolved
  | .unknown => .unresolved

inductive CasualCause where
  | death
  | resignation
  | removal
  | otherwise
  deriving DecidableEq, Repr

/-- Classification and occurrence of an actual casual vacancy are supplied.
    `otherwise` stands for a supplied qualifying cause within the residual wording. -/
structure CasualVacancy where
  cause : CasualCause
  occurredAt : Moment
  deriving DecidableEq, Repr

/-- The applicable calendar interpretation supplies the inclusive last day and
    the five-year anniversary. `none` records an unresolved calculation. -/
structure Calendar where
  sixMonthLastDay : Nat → Option Nat
  fiveYearAnniversary : Nat → Option Nat

/-- The election record here refers to holding the election. The external
    promptness finding accounts for what was possible in the circumstances,
    including an omission where the record supports a finding of breach. -/
structure CasualElection where
  held : EventRecord
  asSoonAsPossible : Finding
  deriving Repr

structure CasualTiming where
  afterVacancy : Finding
  bySixMonthLastDay : Finding
  asSoonAsPossible : Finding
  deriving DecidableEq, Repr

def CasualTiming.compliance (timing : CasualTiming) : Finding :=
  timing.afterVacancy
    |>.both timing.bySixMonthLastDay
    |>.both timing.asSoonAsPossible

/-- Clause (2), election timing. Moment order checks that holding followed
    occurrence. The six-month cap is inclusive and measured from the vacancy
    date. Confirmed absence after the last day establishes breach of the cap. -/
def casualElectionTiming (calendar : Calendar) (vacancy : CasualVacancy)
    (election : CasualElection) : CasualTiming :=
  let deadline := calendar.sixMonthLastDay vacancy.occurredAt.day
  let afterVacancy :=
    match election.held with
    | .occurred heldAt => Finding.ofBool (vacancy.occurredAt.before heldAt)
    | _ => Finding.unresolved
  let bySixMonthLastDay :=
    match deadline, election.held with
    | some lastDay, .occurred heldAt =>
        Finding.ofBool (decide (heldAt.day ≤ lastDay))
    | some lastDay, .absentThrough observedThrough =>
        if lastDay < observedThrough.day then .no else .unresolved
    | _, _ => .unresolved
  ⟨afterVacancy, bySixMonthLastDay, election.asSoonAsPossible⟩

/-- The record identifies the election result for the person and casual vacancy
    under review. That status is an authority input. -/
inductive ElectionStatus where
  | elected (electedAt : Moment)
  | noQualifyingElection
  | unresolved
  deriving DecidableEq, Repr

inductive Article56Qualification where
  | fullTermPermitted
  | qualificationApplies
  | unresolved
  deriving DecidableEq, Repr

inductive CasualTerm where
  | noQualifyingElection
  | electionUnresolved
  | entryDateUnresolved
  | entryPrecedesElection
  | fiveYearTerm (beginsAt : Moment) (anniversaryDay : Option Nat)
      (qualification : Article56Qualification)
  deriving DecidableEq, Repr

/-- Clause (2), tenure. The five-year entitlement runs from entry upon office.
    `fiveYearTerm` reports the ordinary five-year measure with the supplied
    Article 56 qualification. Any adjusted endpoint requires that provision. -/
def casualTerm (calendar : Calendar) (election : ElectionStatus)
    (entry : Option Moment) (qualification : Article56Qualification) : CasualTerm :=
  match election, entry with
  | .noQualifyingElection, _ => .noQualifyingElection
  | .unresolved, _ => .electionUnresolved
  | .elected _, none => .entryDateUnresolved
  | .elected electedAt, some enteredAt =>
      if enteredAt.before electedAt then
        .entryPrecedesElection
      else
        .fiveYearTerm enteredAt (calendar.fiveYearAnniversary enteredAt.day)
          qualification

-- Judicial notes and history (non-operative). The supplied extract gives none for Article 62.

/-- Calendar answers for the sample dates only. -/
private def testCalendar : Calendar :=
  { sixMonthLastDay := fun day => if day = 10 then some 193 else none
    fiveYearAnniversary := fun day => if day = 195 then some 2021 else none }

private def testVacancy : CasualVacancy :=
  ⟨.removal, ⟨10, 1⟩⟩

theorem «example» :
    expirationElectionTimeliness ⟨20, 1⟩ (.occurred ⟨20, 0⟩) = .yes ∧
    expirationElectionTimeliness ⟨20, 1⟩ (.occurred ⟨20, 1⟩) = .no ∧
    expirationElectionTimeliness ⟨20, 1⟩ (.absentThrough ⟨20, 1⟩) = .no := by
  decide

example :
    (casualElectionTiming testCalendar testVacancy
      ⟨.occurred ⟨193, 5⟩, .yes⟩).compliance = .yes ∧
    (casualElectionTiming testCalendar testVacancy
      ⟨.occurred ⟨194, 0⟩, .yes⟩).compliance = .no ∧
    (casualElectionTiming testCalendar testVacancy
      ⟨.occurred ⟨10, 1⟩, .yes⟩).compliance = .no ∧
    (casualElectionTiming testCalendar testVacancy
      ⟨.occurred ⟨10, 2⟩, .unresolved⟩).compliance = .unresolved ∧
    (casualElectionTiming testCalendar testVacancy
      ⟨.occurred ⟨11, 0⟩, .no⟩).compliance = .no ∧
    (casualElectionTiming testCalendar testVacancy
      ⟨.absentThrough ⟨194, 0⟩, .unresolved⟩).compliance = .no := by
  decide

example :
    casualTerm testCalendar (.elected ⟨193, 5⟩) (some ⟨195, 0⟩)
      .qualificationApplies = .fiveYearTerm ⟨195, 0⟩ (some 2021) .qualificationApplies ∧
    casualTerm testCalendar (.elected ⟨193, 5⟩) (some ⟨193, 4⟩)
      .fullTermPermitted = .entryPrecedesElection ∧
    casualTerm testCalendar (.elected ⟨193, 5⟩) none
      .unresolved = .entryDateUnresolved := by
  decide

end Art62

end IndianConstitution.PresidencyC
