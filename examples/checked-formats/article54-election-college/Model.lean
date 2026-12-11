import Lean

namespace IndianConstitution.PresidencyA

inductive Finding where
  | yes
  | no
  | unknown
  deriving DecidableEq, BEq, Repr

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

end Finding

-- The caller supplies a valid civil day in YYYYMMDD form and an order within
-- that day. Unresolved event times or ordering must be reflected in the evidence.
structure Instant where
  day : Nat
  order : Nat := 0
  deriving DecidableEq, Repr

def Instant.before (a b : Instant) : Bool :=
  decide (a.day < b.day ∨ (a.day = b.day ∧ a.order < b.order))

def Instant.year (instant : Instant) : Nat :=
  instant.day / 10000

-- ART 54 | PDF 57 | Electoral college and included territories, subject to roster and status evidence
namespace Art54

-- Classify jurisdictions using their status at the election. The Puducherry
-- constructor identifies the territory across the change of name.
inductive Jurisdiction where
  | state (id : Nat)
  | delhi
  | puducherry
  | otherTerritory (id : Nat)
  | unresolved (id : Nat)
  deriving DecidableEq, BEq, Repr

inductive Seat where
  | councilOfStates
  | houseOfThePeople
  | assembly (jurisdiction : Jurisdiction)
  | other
  | unresolved
  deriving DecidableEq, Repr

structure Member where
  key : Nat
  seat : Seat
  elected : Finding
  deriving DecidableEq, Repr

-- Operative scope of the Explanation in Arts 54 and 55.
-- The status of the special territories before commencement is left open.
def explanationCommencement : Nat := 19950601

def includedState (cutoff : Instant) : Jurisdiction → Finding
  | .state _ => .yes
  | .delhi | .puducherry =>
      if cutoff.day ≥ explanationCommencement then .yes else .unknown
  | .otherTerritory _ => .no
  | .unresolved _ => .unknown

def eligible (cutoff : Instant) (member : Member) : Finding :=
  let qualifyingSeat :=
    match member.seat with
    | .councilOfStates | .houseOfThePeople => .yes
    | .assembly jurisdiction => includedState cutoff jurisdiction
    | .other => .no
    | .unresolved => .unknown
  Finding.both member.elected qualifyingSeat

-- The presidential selection is by this college. Evidence about the actual
-- election and its voting method is supplied separately under Art 55.
structure Roster where
  cutoff : Instant
  members : List Member
  complete : Finding
  deriving Repr

private def selectMembers (cutoff : Instant) : List Member → Option (List Member)
  | [] => some []
  | member :: rest =>
      match eligible cutoff member with
      | .yes => (selectMembers cutoff rest).map (fun selected => member :: selected)
      | .no => selectMembers cutoff rest
      | .unknown => none

private def uniqueKeys : List Member → Bool
  | [] => true
  | member :: rest =>
      !(rest.any (fun other => other.key == member.key)) && uniqueKeys rest

-- The authoritative snapshot must cover both Houses and all qualifying
-- assemblies. Each key identifies an elector in that snapshot.
def electoralCollege (roster : Roster) : Option (List Member) := do
  if roster.complete != .yes then none
  else
    let members ← selectMembers roster.cutoff roster.members
    if uniqueKeys members then some members else none

-- Editorial history. The Seventieth Amendment inserted the Explanation
-- effective 1 June 1995. The 2006 name-change Act took effect 1 October 2006.

theorem «example» :
    eligible ⟨19950531, 0⟩ ⟨1, .assembly .delhi, .yes⟩ = .unknown ∧
    eligible ⟨19950601, 0⟩ ⟨1, .assembly .delhi, .yes⟩ = .yes ∧
    eligible ⟨20260910, 0⟩ ⟨2, .assembly .puducherry, .yes⟩ = .yes ∧
    eligible ⟨20260910, 0⟩ ⟨3, .councilOfStates, .no⟩ = .no ∧
    eligible ⟨20260910, 0⟩ ⟨4, .assembly (.otherTerritory 9), .yes⟩ = .no ∧
    electoralCollege ⟨⟨20260910, 0⟩, [⟨5, .houseOfThePeople, .unknown⟩], .yes⟩ =
      none := by decide

end Art54

end IndianConstitution.PresidencyA
