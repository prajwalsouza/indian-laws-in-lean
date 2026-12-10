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

structure Reading (α : Type) where
  label : String
  applies : α → Bool

structure Cell where
  reading : String
  factCase : String
  outcome : Bool
  deriving BEq, DecidableEq, Repr

structure Report where
  cells : List Cell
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
  ⟨r.label, f.label, r.applies f.value⟩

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
  ⟨cells, consensus facts readings, factsWitness, readingWitness⟩

/-- No candidate set is not evidence that the rule fails. It is an open question. -/
def inspect (facts : Option (Candidates (FactCase α))) (readings : Candidates (Reading α))
    (needed : String) : Inspection :=
  match facts with
  | none => .missingEvidence needed
  | some fs => .checked (assess fs readings)

end IndianLaws.UncertaintyMatrix
