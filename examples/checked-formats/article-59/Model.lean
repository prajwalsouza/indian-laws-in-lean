import Lean

/-!
A finite, explicit sensitivity check. No probability or numeric membership score is
implied. Certainty is relative to the *supplied* candidates. They must be exhaustive
for the claim being made. If that cannot be established, use `inspect` with no list.
-/
namespace IndianLaws.UncertaintyMatrix

/-- Neither the fact set nor the set of readings can silently be empty. -/
structure Candidates (α : Type) where
  first : α
  rest : List α := []

def Candidates.toList (set : Candidates α) : List α := set.first :: set.rest

structure FactCase (α : Type) where
  label : String
  value : α

/-- The locator grounds an interpretation or shows the text being explored.
An illustrative reading is not represented as a legally supported conclusion. -/
inductive ReadingBasis where
  | illustrative (locator : String)
  | citedSupport (locator : String)
  deriving DecidableEq, Repr

structure ReadingTrace where
  label : String
  premise : String
  basis : ReadingBasis
  deriving DecidableEq, Repr

structure Reading (α : Type) where
  trace : ReadingTrace
  applies : α → Bool

structure Cell where
  reading : String
  factCase : String
  outcome : Bool
  deriving BEq, DecidableEq, Repr

structure Report where
  cells : List Cell
  readingTraces : List ReadingTrace
  /-- `none` means the supplied cells do not have a unanimous outcome. -/
  stable : Option Bool
  /-- The two cells keep the reading fixed. -/
  factsWitness : Option (Cell × Cell)
  /-- The two cells keep the facts fixed. -/
  readingWitness : Option (Cell × Cell)
  deriving Repr

inductive Inspection where
  | missingEvidence (needed : String)
  | checked (report : Report)
  deriving Repr

def consensus (facts : Candidates (FactCase α)) (readings : Candidates (Reading α)) :
    Option Bool :=
  let anchor := readings.first.applies facts.first.value
  if readings.toList.all (fun r => facts.toList.all (fun f => r.applies f.value == anchor))
  then some anchor else none

/-- A stable result covers every supplied reading at every supplied fact case. -/
theorem consensus_sound (facts : Candidates (FactCase α)) (readings : Candidates (Reading α))
    (r : Reading α) (f : FactCase α) (answer : Bool)
    (hr : r ∈ readings.toList) (hf : f ∈ facts.toList)
    (h : consensus facts readings = some answer) : r.applies f.value = answer := by
  simp only [consensus] at h
  split at h
  next uniform =>
    have withinReading := List.all_eq_true.mp uniform r hr
    have same := beq_iff_eq.mp (List.all_eq_true.mp withinReading f hf)
    exact same.trans (Option.some.inj h)
  next _ => contradiction

def makeCell (r : Reading α) (f : FactCase α) : Cell :=
  ⟨r.trace.label, f.label, r.applies f.value⟩

private def opposingCell (line : Candidates Cell) : Option (Cell × Cell) :=
  line.rest.findSome? fun other =>
    if other.outcome != line.first.outcome then some (line.first, other) else none

/-- Compare each case with a fixed anchor on one axis at a time. Any disagreement
on that axis has a witness against the anchor, so no pairwise scan is needed. -/
def assess (facts : Candidates (FactCase α)) (readings : Candidates (Reading α)) : Report :=
  let cells := readings.toList.flatMap fun r => facts.toList.map (makeCell r)
  let factsWitness := readings.toList.findSome? fun r =>
    opposingCell ⟨makeCell r facts.first, facts.rest.map (makeCell r)⟩
  let readingWitness := facts.toList.findSome? fun f =>
    opposingCell ⟨makeCell readings.first f, readings.rest.map fun r => makeCell r f⟩
  ⟨cells, readings.toList.map Reading.trace, consensus facts readings, factsWitness, readingWitness⟩

/-- No candidate set is not evidence that the rule fails. It is an open question. -/
def inspect (facts : Option (Candidates (FactCase α))) (readings : Candidates (Reading α))
    (needed : String) : Inspection :=
  match facts with
  | none => .missingEvidence needed
  | some fs => .checked (assess fs readings)

end IndianLaws.UncertaintyMatrix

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

-- This layer binds the illustrative XML alternatives to the same legal case.
-- Qualification includes an existing seat, qualifying election and no separate
-- vacancy event. Those are supplied facts, not determined by the calendar.
inductive SeatPremise where
  | established | ruledOut | unknown
  deriving DecidableEq, Repr

inductive ReadingCoverage where
  | missingEvidence
  | outsideFixture
  | illustrativePair (instant date : Bool)
  deriving DecidableEq, Repr

/-- Only witness the contested narrow same-day interval projected in the XML.
A record outside that interval does not establish a general legal answer. -/
def illustrativeSeatProjection (seat : SeatPremise) (entry : Option Moment)
    (query : Moment) : ReadingCoverage :=
  match seat, entry with
  | .ruledOut, _ => .outsideFixture
  | .unknown, _ | _, none => .missingEvidence
  | .established, some t =>
      if t.day = query.day ∧ query.tick < t.tick
      then .illustrativePair (vacantAtEntryInstant t query) (vacantOnEntryDate t query)
      else .outsideFixture

theorem projectedPairAlwaysShowsTheStatedContrast
    (seat : SeatPremise) (entry : Option Moment) (query : Moment) (i d : Bool)
    (h : illustrativeSeatProjection seat entry query = .illustrativePair i d) :
    i = false ∧ d = true := by
  cases seat <;> cases entry <;> simp [illustrativeSeatProjection] at h
  rename_i t
  split at h
  next inside =>
    have qi : ¬ t.tick ≤ query.tick := by omega
    have same := inside.1
    simp [vacantAtEntryInstant, vacantOnEntryDate, same, qi] at h
    exact h
  next outside => contradiction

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
/-- Treat the entry event as the boundary; earlier times the same day do not qualify. -/
def entryInstantReading (query : Moment) : Reading Moment :=
  ⟨⟨"Exact entry instant", "Use the actual entry event as the cutoff.",
    .illustrative "Constitution, Article 59(1), official PDF p. 59"⟩,
    fun entry => vacantAtEntryInstant entry query⟩

open IndianLaws.UncertaintyMatrix in
/-- Treat the entry date as the boundary; the stated hour does not change the answer. -/
def entryDateReading (query : Moment) : Reading Moment :=
  ⟨⟨"Whole entry date", "Use the calendar date alone; do not use the entry hour.",
    .illustrative "Constitution, Article 59(1), official PDF p. 59"⟩,
    fun entry => vacantOnEntryDate entry query⟩

open IndianLaws.UncertaintyMatrix in
/-- Keep each admitted entry scenario and each illustrative reading visible.
Supply a list only when it exhausts the fact possibilities relevant to this case. -/
def vacancyAcrossEntryCases (entries : Option (Candidates (FactCase Moment))) (query : Moment) :
    Inspection :=
  inspect entries
    ⟨entryInstantReading query, [entryDateReading query]⟩
    "The day and time the President entered office, or an exhaustive set of alternatives"

open IndianLaws.UncertaintyMatrix in
section
private def twoTimes : Candidates (FactCase Moment) :=
  ⟨⟨"Early entry", ⟨10, 8⟩⟩, [⟨"Late entry", ⟨10, 12⟩⟩]⟩

private def publicCase (query : Moment) : Report :=
  match vacancyAcrossEntryCases (some twoTimes) query with
  | .checked report => report
  | .missingEvidence _ => ⟨[], [], none, none, none⟩

-- At 9 a.m. on day 10: both uncertainties matter, independently.
example : (publicCase ⟨10, 9⟩).cells.map Cell.outcome = [true, false, true, true] := by decide
example : (publicCase ⟨10, 9⟩).stable = none := by decide
example : (publicCase ⟨10, 9⟩).factsWitness =
    some (⟨"Exact entry instant", "Early entry", true⟩,
          ⟨"Exact entry instant", "Late entry", false⟩) := by decide
example : (publicCase ⟨10, 9⟩).readingWitness =
    some (⟨"Exact entry instant", "Late entry", false⟩,
          ⟨"Whole entry date", "Late entry", true⟩) := by decide

-- Both witnesses can be traced to named premises and their non-authoritative basis.
example : (publicCase ⟨10, 9⟩).readingTraces.map ReadingTrace.basis =
    List.replicate 2 (.illustrative "Constitution, Article 59(1), official PDF p. 59") := by decide
example : (publicCase ⟨10, 9⟩).readingTraces.map ReadingTrace.premise =
    ["Use the actual entry event as the cutoff.",
     "Use the calendar date alone; do not use the entry hour."] := by decide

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
