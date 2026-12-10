import Lean

/-!
Public WIP: source, scope and limits in SOURCES.md#parliament.
Primary publication: https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=67
Primary publication: https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=75
Primary publication: https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=77
-/

namespace ConstitutionPilot.Parliament

-- Art. 79. These are institutional components, not three voting chambers.
inductive Component where
  | president | councilOfStates | houseOfPeople
  deriving DecidableEq, Repr

def constitutionOfParliament : List Component :=
  [.president, .councilOfStates, .houseOfPeople]

-- Art. 80. Configuration of seats, not instantaneous officeholder occupancy.
structure CouncilPlan where
  nominatedSeats : Nat
  representativeSeats : Nat
  fourthScheduleAllocation : Bool
  presidentialNomination : Bool
  nomineesQualifiedUnderClause3 : Bool
  stateElectionByElectedAssemblyUsingPrStv : Bool
  unionTerritorySelectionUnderParliamentaryLaw : Bool

def councilConforms (x : CouncilPlan) : Bool :=
  x.nominatedSeats == 12 && x.representativeSeats ≤ 238 &&
  x.fourthScheduleAllocation && x.presidentialNomination &&
  x.nomineesQualifiedUnderClause3 &&
  x.stateElectionByElectedAssemblyUsingPrStv &&
  x.unionTerritorySelectionUnderParliamentaryLaw

-- Art. 100(1). This takes ordinary votes *excluding the presider*.
-- Other constitutional voting rules have priority; quorums are checked separately.
inductive Outcome where
  | carried | lost | castingVoteRequired | outsideOrdinaryRule
  deriving DecidableEq, Repr

def ordinaryDecision (specialRule : Bool) (yes no : Nat) (casting : Option Bool) : Outcome :=
  if specialRule then .outsideOrdinaryRule
  else if no < yes then .carried
  else if yes < no then .lost
  else match casting with
    | none => .castingVoteRequired
    | some true => .carried
    | some false => .lost

-- Art. 100(2). These circumstances alone are not invalidating grounds.
inductive ProceedingsObjection where
  | membershipVacancy | laterDiscoveredUnauthorizedParticipation | other
  deriving DecidableEq

def objectionBlockedBy100_2 : ProceedingsObjection → Bool
  | .membershipVacancy | .laterDiscoveredUnauthorizedParticipation => true
  | .other => false

-- Art. 100(3)-(4). Comparison uses headcount; no rounded-down tenth.
-- An externally established statutory replacement, if any, is passed as input.
def hasQuorum (total present : Nat) (statutoryMinimum : Option Nat) : Bool :=
  match statutoryMinimum with
  | none => decide (total ≤ 10 * present)
  | some minimum => decide (minimum ≤ present)

inductive MeetingDuty where
  | adjournOrSuspendUntilQuorum | noQuorumBasedDuty
  deriving DecidableEq, Repr

def meetingDuty (total present : Nat) (statutoryMinimum : Option Nat) : MeetingDuty :=
  if hasQuorum total present statutoryMinimum then .noQuorumBasedDuty
  else .adjournOrSuspendUntilQuorum

-- Art. 102(1)-(2). Inputs denote established facts, not guesses about people.
-- 'ministerOnly' never means a concurrent independent office is excused.
structure MemberFacts where
  nonMinisterialOfficeOfProfit : Bool
  officeExemptedByLaw : Bool
  ministerOnly : Bool
  unsoundMind : Bool
  declaredByCompetentCourt : Bool
  undischargedInsolvent : Bool
  isIndianCitizen : Bool
  voluntarilyAcquiredForeignCitizenship : Bool
  acknowledgesForeignAllegianceOrAdherence : Bool
  disqualifiedByParliamentaryLaw : Bool
  disqualifiedUnderTenthSchedule : Bool

def grounds102_1 (x : MemberFacts) : Bool :=
  (x.nonMinisterialOfficeOfProfit && !x.officeExemptedByLaw) ||
  (x.unsoundMind && x.declaredByCompetentCourt) ||
  x.undischargedInsolvent || !x.isIndianCitizen ||
  x.voluntarilyAcquiredForeignCitizenship ||
  x.acknowledgesForeignAllegianceOrAdherence ||
  x.disqualifiedByParliamentaryLaw

def disqualifiedForBeingMember (x : MemberFacts) : Bool :=
  grounds102_1 x || x.disqualifiedUnderTenthSchedule

def disqualifiedForBeingChosenUnder102_1 := grounds102_1

-- Three universal checks; the empty optional return means vote is still owed.
theorem tieNeedsCasting (n : Nat) :
    ordinaryDecision false n n none = .castingVoteRequired := by
  simp [ordinaryDecision]

theorem constitutionExceptionHasPriority (yes no : Nat) (cv : Option Bool) :
    ordinaryDecision true yes no cv = .outsideOrdinaryRule := by
  simp [ordinaryDecision]

theorem tenthScheduleSuffices (x : MemberFacts)
    (h : x.disqualifiedUnderTenthSchedule = true) :
    disqualifiedForBeingMember x = true := by
  simp [disqualifiedForBeingMember, h]

-- 12 scenario checks.
example : constitutionOfParliament.length = 3 := by decide
example : councilConforms ⟨12, 238, true, true, true, true, true⟩ = true := by decide
example : councilConforms ⟨12, 239, true, true, true, true, true⟩ = false := by decide
example : councilConforms ⟨12, 238, false, true, true, true, true⟩ = false := by decide
example : ordinaryDecision false 50 50 (some false) = .lost := by decide
example : ordinaryDecision false 51 50 (some false) = .carried := by decide
example : meetingDuty 543 54 none = .adjournOrSuspendUntilQuorum := by decide
example : meetingDuty 543 55 none = .noQuorumBasedDuty := by decide
example : meetingDuty 543 54 (some 50) = .noQuorumBasedDuty := by decide

def eligibleExample : MemberFacts :=
  ⟨false, false, false, false, false, false, true, false, false, false, false⟩

example : disqualifiedForBeingMember { eligibleExample with ministerOnly := true } = false := by decide
example : disqualifiedForBeingMember { eligibleExample with unsoundMind := true } = false := by decide
example : disqualifiedForBeingMember { eligibleExample with unsoundMind := true, declaredByCompetentCourt := true } = true := by decide


-- Public input wrapper. Ordinary votes exclude the presiding officer.
-- A statutory quorum, if supplied, is evidence, not inferred here.
inductive CheckedVote where
  | invalidCounts | noQuorum | decision (outcome : Outcome)
  deriving DecidableEq, Repr

def checkOrdinaryVote (total present yes no : Nat) (statutoryMinimum : Option Nat)
    (specialRule : Bool) (castingVote : Option Bool) : CheckedVote :=
  if total = 0 ∨ total < present ∨ present < yes + no then .invalidCounts
  else if !hasQuorum total present statutoryMinimum then .noQuorum
  else .decision (ordinaryDecision specialRule yes no castingVote)

example : checkOrdinaryVote 543 544 1 0 none false none = .invalidCounts := by decide
example : checkOrdinaryVote 543 55 56 0 none false none = .invalidCounts := by decide
example : checkOrdinaryVote 543 54 1 0 none false none = .noQuorum := by decide
example : checkOrdinaryVote 543 55 1 0 none false none = .decision .carried := by decide
example : checkOrdinaryVote 543 55 27 27 none false none = .decision .castingVoteRequired := by decide
example : checkOrdinaryVote 543 55 27 27 none false (some false) = .decision .lost := by decide
example : checkOrdinaryVote 543 54 1 0 (some 50) false none = .decision .carried := by decide
example : checkOrdinaryVote 543 55 1 0 none true none = .decision .outsideOrdinaryRule := by decide

end ConstitutionPilot.Parliament
