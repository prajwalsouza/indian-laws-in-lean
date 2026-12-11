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

-- ART 56 | PDF 58 | Term, early cessation, holdover and notice; calendar, resignation effect, impeachment and promptness require external findings.
namespace Art56

structure Resignation where
  written : Finding
  underPresidentsHand : Finding
  addressedToVicePresident : Finding
  addressing : Moment
  takesEffect : Moment
  deriving Repr

/-- Clause (1) proviso (a). The form and the effective instant are separate. -/
def Resignation.properForm (resignation : Resignation) : Finding :=
  resignation.written.both
    (resignation.underPresidentsHand.both resignation.addressedToVicePresident)

structure Impeachment where
  constitutionalViolationGround : Finding
  prescribedProcedureSatisfied : Finding
  takesEffect : Moment
  deriving Repr

structure Tenure where
  entered : Instant
  fiveYearExpiration : Option Instant
  resignation : Option Resignation
  impeachment : Option Impeachment
  successorEntry : Moment
  deriving Repr

inductive Status where
  | beforeEntry
  | withinTerm
  | holdingOver
  | ceased
  | uncertain
  deriving DecidableEq, Repr

def Status.holdsOffice : Status → Finding
  | .withinTerm | .holdingOver => .yes
  | .beforeEntry | .ceased => .no
  | .uncertain => .unknown

/-- An event supplied before the incumbent's entry requires resolution. -/
def cessationBy (entered query : Instant) (event : Moment) : Finding :=
  match event with
  | .known time =>
      if time < entered then .unknown else event.byTime query
  | _ => event.byTime query

def Tenure.resignedBy (tenure : Tenure) (query : Instant) : Finding :=
  match tenure.resignation with
  | none => .no
  | some resignation =>
      resignation.properForm.both
        ((resignation.addressing.byTime query).both
          (cessationBy tenure.entered query resignation.takesEffect))

/-- Clause (1) proviso (b). The referenced procedure is an external input. -/
def Tenure.removedBy (tenure : Tenure) (query : Instant) : Finding :=
  match tenure.impeachment with
  | none => .no
  | some impeachment =>
      impeachment.constitutionalViolationGround.both
        (impeachment.prescribedProcedureSatisfied.both
          (cessationBy tenure.entered query impeachment.takesEffect))

/-
Clause (1) and proviso (c). The scheduled term starts at entry and ends at
the supplied five-year expiration. A qualifying successor's actual entry
ends the incumbent's tenure, including any holdover. The offices and legal
events represented by the inputs are assumed to concern this incumbent.
`none` for an early-cessation record means no such event in the scenario.
-/
def Tenure.statusAt (tenure : Tenure) (query : Instant) : Status :=
  if query < tenure.entered then .beforeEntry
  else
    match (tenure.resignedBy query).either
      ((tenure.removedBy query).either
        (cessationBy tenure.entered query tenure.successorEntry)) with
    | .yes => .ceased
    | .unknown => .uncertain
    | .no =>
        match tenure.fiveYearExpiration with
        | none => .uncertain
        | some expiration =>
            if expiration ≤ tenure.entered then .uncertain
            else if query < expiration then .withinTerm
            else .holdingOver

structure Notice where
  byVicePresident : Finding
  toSpeakerOfHouseOfPeople : Finding
  communicated : Moment
  forthwith : Finding
  deriving Repr

inductive NoticeStatus where
  | notTriggeredByQuery
  | outstanding
  | timely
  | late
  | uncertain
  deriving DecidableEq, Repr

/-
Clause (2). Addressing a resignation of the specified form triggers the
Vice-President's duty. A qualifying communication must reach the specified
recipient. `forthwith` is an assessment of promptness for that communication.
An outstanding duty carries no automatic finding about elapsed time.
-/
def noticeStatusAt (resignation : Resignation) (notice : Notice)
    (query : Instant) : NoticeStatus :=
  match resignation.properForm.both (resignation.addressing.byTime query) with
  | .no => .notTriggeredByQuery
  | .unknown => .uncertain
  | .yes =>
      match notice.byVicePresident.both
        (notice.toSpeakerOfHouseOfPeople.both (notice.communicated.byTime query)) with
      | .no => .outstanding
      | .unknown => .uncertain
      | .yes =>
          match resignation.addressing, notice.communicated with
          | .known addressed, .known communicated =>
              if communicated < addressed then .outstanding
              else
                match notice.forthwith with
                | .yes => .timely
                | .no => .late
                | .unknown => .uncertain
          | _, _ => .uncertain

-- Source notes on this page concern preceding text. No judicial note is supplied for Art 56.

private def sampleTenure : Tenure :=
  ⟨10, some 50, none, none, .known 55⟩

theorem «example» :
    sampleTenure.statusAt 9 = .beforeEntry ∧
    sampleTenure.statusAt 10 = .withinTerm ∧
    sampleTenure.statusAt 49 = .withinTerm ∧
    sampleTenure.statusAt 50 = .holdingOver ∧
    sampleTenure.statusAt 55 = .ceased := by
  decide

private def sampleResignation : Resignation :=
  ⟨.yes, .yes, .yes, .known 20, .known 22⟩

example :
    ({ sampleTenure with resignation := some sampleResignation }).statusAt 20 =
      .withinTerm ∧
    ({ sampleTenure with resignation := some sampleResignation }).statusAt 22 =
      .ceased ∧
    noticeStatusAt sampleResignation ⟨.yes, .yes, .known 21, .unknown⟩ 21 =
      .uncertain ∧
    noticeStatusAt sampleResignation ⟨.yes, .no, .known 21, .yes⟩ 21 =
      .outstanding := by
  decide

example :
    ({ sampleTenure with impeachment := some ⟨.yes, .no, .known 25⟩ }).statusAt 25 =
      .withinTerm ∧
    ({ sampleTenure with impeachment := some ⟨.yes, .unknown, .known 25⟩ }).statusAt 25 =
      .uncertain ∧
    ({ sampleTenure with impeachment := some ⟨.yes, .yes, .known 25⟩ }).statusAt 25 =
      .ceased := by
  decide

end Art56

-- ART 57 | PDF 59 | Re-election of an incumbent or former President; other constitutional conditions are externally assessed.
namespace Art57

inductive Result where
  | eligible
  | barredByOtherProvisions
  | outsideReelectionRule
  | uncertain
  deriving DecidableEq, Repr

/-
A qualifying entry into presidential office by the assessment instant
covers current and former holders. The entry may be the first verified
entry, irrespective of how many terms followed. Other constitutional
conditions are assessed as of the query, including electoral qualifications.
The rule supplies no numerical limit on terms.
-/
def assess (verifiedEntry : Moment) (query : Instant)
    (otherConstitutionalConditionsMet : Finding) : Result :=
  match verifiedEntry.byTime query with
  | .no => .outsideReelectionRule
  | .unknown => .uncertain
  | .yes =>
      match otherConstitutionalConditionsMet with
      | .yes => .eligible
      | .no => .barredByOtherProvisions
      | .unknown => .uncertain

-- No history or judicial note is supplied for Art 57.

theorem «example» :
    assess (.known 10) 10 .yes = .eligible ∧
    assess (.known 10) 100 .no = .barredByOtherProvisions ∧
    assess (.known 10) 9 .yes = .outsideReelectionRule ∧
    assess .absent 100 .yes = .outsideReelectionRule ∧
    assess (.known 10) 100 .unknown = .uncertain := by
  decide

end Art57

end IndianConstitution.PresidencyB
