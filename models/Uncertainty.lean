import Lean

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

end Article59
end IndianConstitution.Uncertainty
