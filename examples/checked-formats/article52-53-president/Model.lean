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

-- ART 52 | PDF 57 | Existence of the office and evidence of its establishment
namespace Art52

inductive Office where
  | presidentOfIndia
  deriving DecidableEq, Repr

def requiredOffice : Office := .presidentOfIndia

-- The duty concerns the office itself. The supplied text gives no vacancy or
-- officeholder test.
def satisfies (officeExists : Office → Finding) : Finding :=
  officeExists requiredOffice

theorem «example» :
    satisfies (fun _ => .yes) = .yes ∧
    satisfies (fun _ => .no) = .no ∧
    satisfies (fun _ => .unknown) = .unknown := by decide

end Art52

-- ART 53 | PDF 57 | Vesting, exercise and savings, subject to constitutional and legal evidence
namespace Art53

inductive Authority where
  | president
  | stateGovernment (stateId : Nat)
  | otherAuthority (authorityId : Nat)
  deriving DecidableEq, Repr

def unionExecutivePowerHolder : Authority := .president
def defenceForcesSupremeCommandHolder : Authority := .president

inductive ExerciseRoute where
  | directByPresident
  | throughOfficer (officerId : Nat) (subordinateToPresident : Finding)
  | outsidePresidentialRoute
  deriving Repr

-- Clause (1) requires a presidential route and conformity with the Constitution.
-- The caller supplies the finding on constitutional conformity for the act.
def executiveExercise (route : ExerciseRoute) (constitutionalConformity : Finding) :
    Finding :=
  let routeAllowed :=
    match route with
    | .directByPresident => .yes
    | .throughOfficer _ subordinateToPresident => subordinateToPresident
    | .outsidePresidentialRoute => .no
  Finding.both routeAllowed constitutionalConformity

structure ExistingAssignment where
  recipient : Authority
  conferredByExistingLaw : Finding

structure ParliamentaryConferral where
  recipient : Authority
  conferredByParliamentByLaw : Finding

def isAuthorityOtherThanPresident : Authority → Finding
  | .president => .no
  | .stateGovernment _ | .otherAuthority _ => .yes

-- Clauses (3)(a) and (3)(b) return findings on coverage by the respective savings.
-- Positive coverage rules out a deemed transfer or a bar arising from Art 53
-- itself. Independent transfer, validity and exercise questions remain external.
-- The legal meaning and application of "existing law" are supplied as evidence.
def existingAssignmentCovered (assignment : ExistingAssignment) : Finding :=
  Finding.both (isAuthorityOtherThanPresident assignment.recipient)
    assignment.conferredByExistingLaw

def parliamentaryConferralCovered (conferral : ParliamentaryConferral) : Finding :=
  Finding.both (isAuthorityOtherThanPresident conferral.recipient)
    conferral.conferredByParliamentByLaw

theorem «example» :
    executiveExercise (.throughOfficer 4 .no) .yes = .no ∧
    executiveExercise (.throughOfficer 4 .unknown) .yes = .unknown ∧
    existingAssignmentCovered ⟨.stateGovernment 2, .yes⟩ = .yes ∧
    existingAssignmentCovered ⟨.otherAuthority 2, .unknown⟩ = .unknown ∧
    parliamentaryConferralCovered ⟨.otherAuthority 2, .yes⟩ = .yes ∧
    parliamentaryConferralCovered ⟨.president, .yes⟩ = .no := by decide

end Art53

end IndianConstitution.PresidencyA
