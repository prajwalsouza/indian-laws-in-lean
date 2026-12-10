import Lean
import UncertaintyMatrix

/-!
Public WIP: source, scope and limits in SOURCES.md#uncertain-time.
Primary publication: https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=59
-/

namespace IndianConstitution.Uncertainty

/-- State what we know without pretending that an open question is false.
"disputed" means two stated readings give different answers in this case.
"insufficientFacts" means the input does not establish one answer. -/
inductive Result where
  | yes | no | disputed | insufficientFacts
  deriving DecidableEq, Repr

def compareReadings (first second : Bool) : Result :=
  match first, second with
  | true, true => .yes
  | false, false => .no
  | _, _ => .disputed

theorem agreedYesRequiresBoth (first second : Bool)
    (agreement : compareReadings first second = .yes) :
    first = true ∧ second = true := by
  cases first <;> cases second <;> simp_all [compareReadings]

/-- Inclusive bounds, based on evidence, for an uncertain number.
No probability distribution is assumed. The interval says what is still possible. -/
structure Bounds where
  low : Nat
  high : Nat
  valid : low ≤ high

def assessThreshold (known : Option Bounds) (atLeast : Nat) : Result :=
  match known with
  | none => .insufficientFacts
  | some b =>
      if atLeast ≤ b.low then .yes
      else if b.high < atLeast then .no
      else .insufficientFacts

theorem threshold_yes_sound (b : Bounds) (threshold actual : Nat)
    (within : b.low ≤ actual ∧ actual ≤ b.high)
    (answer : assessThreshold (some b) threshold = .yes) :
    threshold ≤ actual := by
  by_cases h : threshold ≤ b.low
  · exact Nat.le_trans h within.1
  · by_cases h' : b.high < threshold <;> simp [assessThreshold, h, h'] at answer

theorem threshold_no_sound (b : Bounds) (threshold actual : Nat)
    (within : b.low ≤ actual ∧ actual ≤ b.high)
    (answer : assessThreshold (some b) threshold = .no) :
    actual < threshold := by
  by_cases h : threshold ≤ b.low
  · simp [assessThreshold, h] at answer
  · by_cases h' : b.high < threshold
    · exact Nat.lt_of_le_of_lt within.2 h'
    · simp [assessThreshold, h, h'] at answer

example : assessThreshold (some ⟨59, 61, by decide⟩) 60 = .insufficientFacts := by decide
example : assessThreshold (some ⟨60, 61, by decide⟩) 60 = .yes := by decide
example : assessThreshold (some ⟨56, 59, by decide⟩) 60 = .no := by decide
example : assessThreshold none 60 = .insufficientFacts := by decide

/- Article 59(1), September 2026 edition, PDF p. 59.
This fixture assumes the President-elect already held the legislative seat
and that no other event vacated it. These are two readings to compare,
not a ruling that either one applies. -/
namespace Article59
structure Moment where
  day : Nat
  tick : Nat

def vacantAtEntryInstant (entry query : Moment) : Bool :=
  decide (entry.day < query.day ∨ (entry.day = query.day ∧ entry.tick ≤ query.tick))

def vacantOnEntryDate (entry query : Moment) : Bool :=
  decide (entry.day ≤ query.day)

def vacancy (entry : Option Moment) (query : Moment) : Result :=
  match entry with
  | none => .insufficientFacts
  | some moment =>
      compareReadings (vacantAtEntryInstant moment query) (vacantOnEntryDate moment query)

def entersAtNoon : Moment := ⟨10, 12⟩
example : vacancy (some entersAtNoon) ⟨9, 23⟩ = .no := by decide
example : vacancy (some entersAtNoon) ⟨10, 9⟩ = .disputed := by decide
example : vacancy (some entersAtNoon) ⟨10, 12⟩ = .yes := by decide
example : vacancy none ⟨10, 9⟩ = .insufficientFacts := by decide

theorem laterDatesAgree (entry query : Moment) (later : entry.day < query.day) :
    vacancy (some entry) query = .yes := by
  have inclusive : entry.day ≤ query.day := by omega
  simp [vacancy, vacantAtEntryInstant, vacantOnEntryDate, later, inclusive, compareReadings]

open IndianLaws.UncertaintyMatrix in
/-- Keep each admitted entry scenario and each illustrative reading visible.
Supply a list only when it exhausts the fact possibilities relevant to this case. -/
def vacancyAcrossEntryCases (entries : Option (Candidates (FactCase Moment))) (query : Moment) :
    Inspection :=
  inspect entries
    ⟨⟨"Exact entry instant", fun entry => vacantAtEntryInstant entry query⟩,
      [⟨"Whole entry date", fun entry => vacantOnEntryDate entry query⟩]⟩
    "The day and time the President entered office, or an exhaustive set of alternatives"

open IndianLaws.UncertaintyMatrix in
section
private def twoTimes : Candidates (FactCase Moment) :=
  ⟨⟨"Early entry", ⟨10, 8⟩⟩, [⟨"Late entry", ⟨10, 12⟩⟩]⟩

private def publicCase (query : Moment) : Report :=
  match vacancyAcrossEntryCases (some twoTimes) query with
  | .checked report => report
  | .missingEvidence _ => ⟨[], none, none, none⟩

-- At 9 a.m. on day 10: both uncertainties matter, independently.
example : (publicCase ⟨10, 9⟩).cells.map Cell.outcome = [true, false, true, true] := by decide
example : (publicCase ⟨10, 9⟩).stable = none := by decide
example : (publicCase ⟨10, 9⟩).factsWitness =
    some (⟨"Exact entry instant", "Early entry", true⟩,
          ⟨"Exact entry instant", "Late entry", false⟩) := by decide
example : (publicCase ⟨10, 9⟩).readingWitness =
    some (⟨"Exact entry instant", "Late entry", false⟩,
          ⟨"Whole entry date", "Late entry", true⟩) := by decide

-- At the threshold and after it: yes under both readings and times.
example : (publicCase ⟨10, 12⟩).stable = some true := by decide
example : (publicCase ⟨11, 0⟩).stable = some true ∧
    (publicCase ⟨11, 0⟩).factsWitness = none ∧ (publicCase ⟨11, 0⟩).readingWitness = none := by decide

-- Before either possible entry date: no under both readings and times.
example : (publicCase ⟨9, 23⟩).stable = some false := by decide

-- With known facts a reading dispute is not a missing fact.
private def knownTime : Inspection :=
  vacancyAcrossEntryCases (some ⟨⟨"Confirmed noon entry", ⟨10, 12⟩⟩, []⟩) ⟨10, 9⟩
example : (match knownTime with
  | .checked r => r.factsWitness.isNone && r.readingWitness.isSome
  | .missingEvidence _ => false) = true := by decide

-- With two possible dates, facts can matter without a reading dispute.
private def dateOnly : Inspection :=
  vacancyAcrossEntryCases
    (some ⟨⟨"Prior day", ⟨9, 12⟩⟩, [⟨"Following day", ⟨11, 12⟩⟩]⟩) ⟨10, 9⟩
example : (match dateOnly with
  | .checked r => r.factsWitness.isSome && r.readingWitness.isNone
  | .missingEvidence _ => false) = true := by decide

example : (match vacancyAcrossEntryCases none ⟨10, 9⟩ with
  | .missingEvidence needed => !needed.isEmpty
  | .checked _ => false) = true := by decide
end

end Article59
end IndianConstitution.Uncertainty
