import Lean

namespace IndianConstitution.CitizenshipAtCommencement

inductive Uncertainty where
  | evidenceGap
  | authorityActOpen
  | both
  deriving DecidableEq, Repr

inductive Finding where
  | yes
  | no
  | unknown (reason : Uncertainty)
  deriving DecidableEq, Repr

def missing : Finding := .unknown .evidenceGap

def Uncertainty.merge (a b : Uncertainty) : Uncertainty :=
  if a = b then a else .both

def Finding.negate : Finding → Finding
  | .yes => .no
  | .no => .yes
  | .unknown reason => .unknown reason

def Finding.conj : Finding → Finding → Finding
  | .no, _ => .no
  | _, .no => .no
  | .yes, b => b
  | a, .yes => a
  | .unknown a, .unknown b => .unknown (a.merge b)

def Finding.disj (a b : Finding) : Finding :=
  (a.negate.conj b.negate).negate

/-!
Article 5 only, Legislative Department edition dated 10 September 2026, PDF p. 35.
The result establishes an Article 5 ground, not present citizenship or the application
of other articles. The caller supplies legal classifications of domicile, territory
and ordinary residence as of commencement.
-/

def Finding.any (findings : List Finding) : Finding :=
  findings.foldr Finding.disj .no

-- Inclusive bounds. Supply an interval only when the evidence supports it.
structure Bounds where
  lower : Nat
  upper : Nat
  ordered : lower ≤ upper

def Bounds.exact (n : Nat) : Bounds :=
  ⟨n, n, Nat.le_refl n⟩

def atLeast (minimum : Nat) : Option Bounds → Finding
  | none => missing
  | some b =>
      if minimum ≤ b.lower then .yes
      else if b.upper < minimum then .no
      else missing

structure Births where
  person : Finding := missing
  parentOne : Finding := missing
  parentTwo : Finding := missing

def Births.any (births : Births) : Finding :=
  Finding.any [births.person, births.parentOne, births.parentTwo]

-- ART 5 | PDF 35 | Commencement citizenship with domicile, territorial membership and ordinary residence supplied as findings
structure Article5Evidence where
  domicileInIndiaAtCommencement : Finding := missing
  birthsInTerritoryOfIndia : Births := {}
  -- Completed years of qualifying ordinary residence in the period
  -- immediately preceding commencement, under the applicable meaning.
  precedingOrdinaryResidenceYears : Option Bounds := none

-- Clauses (a) and (b) cover the person's and either parent's birth.
-- Clause (c) supplies the alternative five-year route. Domicile gates all three.
def article5 (e : Article5Evidence) : Finding :=
  e.domicileInIndiaAtCommencement.conj
    (e.birthsInTerritoryOfIndia.any.disj (atLeast 5 e.precedingOrdinaryResidenceYears))

private def residenceCase5 (years : Bounds) : Article5Evidence :=
  { domicileInIndiaAtCommencement := .yes
    birthsInTerritoryOfIndia := ⟨.no, .no, .no⟩
    precedingOrdinaryResidenceYears := some years }

example : article5 (residenceCase5 (Bounds.exact 5)) = .yes ∧
    article5 (residenceCase5 (Bounds.exact 4)) = .no ∧
    article5 (residenceCase5 ⟨4, 5, by decide⟩) = missing := by decide

example : article5
    { domicileInIndiaAtCommencement := .no
      birthsInTerritoryOfIndia := { parentTwo := .yes } } = .no ∧
    article5 { birthsInTerritoryOfIndia := { parentTwo := .yes } } = missing := by decide

example :
    article5 { domicileInIndiaAtCommencement := .yes
               birthsInTerritoryOfIndia := { person := .yes } } = .yes ∧
    article5 { domicileInIndiaAtCommencement := .yes
               birthsInTerritoryOfIndia := ⟨.no, .no, .no⟩ } = missing := by decide

-- One parent is sufficient even with no established birthplace for the other.
example : article5 { domicileInIndiaAtCommencement := .yes, birthsInTerritoryOfIndia := { parentTwo := .yes } } = .yes := by decide

end IndianConstitution.CitizenshipAtCommencement
