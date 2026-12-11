import Lean

namespace ConstitutionPilot.Parliament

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

-- Art. 100(3)-(4), source-linked executable evidence layer.
-- The compatibility functions above accept already established premises.
-- A missing parliamentary-law check must never be passed there as 'none'.
inductive QuorumAuthority where
  | defaultTextEstablished
  | replacementEstablished (minimum : Nat)
  | unresolved
  deriving DecidableEq, Repr

inductive QuorumFinding where
  | quorum | noQuorum | unresolved
  deriving DecidableEq, Repr

/-- Absent/inconsistent headcounts or unknown governing minimum do not settle
quorum. Positive, coherent headcounts are supplied facts, not inferred votes. -/
def quorumFinding (authority : QuorumAuthority) (counts : Option (Nat × Nat)) :
    QuorumFinding :=
  match counts with
  | none => .unresolved
  | some (total, present) =>
    if total = 0 ∨ total < present then .unresolved else
      match authority with
      | .unresolved => .unresolved
      | .defaultTextEstablished => if hasQuorum total present none then .quorum else .noQuorum
      | .replacementEstablished minimum =>
          if hasQuorum total present (some minimum) then .quorum else .noQuorum

inductive EstablishedFact where
  | yes | no | unknown
  deriving DecidableEq, Repr

inductive QuorumDutyFinding where
  | adjournOrSuspendUntilQuorum | noQuorumBasedDuty | outsideThisScope | unresolved
  deriving DecidableEq, Repr

/-- A conclusion under clause (4) requires a meeting in progress and the
specified person established as Chairman, Speaker or acting as such. This does
not resolve other duties or powers. -/
def quorumDutyFinding (meetingInProgress presiderEstablished : EstablishedFact)
    (finding : QuorumFinding) : QuorumDutyFinding :=
  match meetingInProgress, presiderEstablished, finding with
  | .no, _, _ | _, .no, _ => .outsideThisScope
  | .yes, .yes, .noQuorum => .adjournOrSuspendUntilQuorum
  | .yes, .yes, .quorum => .noQuorumBasedDuty
  | _, _, _ => .unresolved

theorem unknownAuthorityNeverSettlesQuorum (counts : Option (Nat × Nat)) :
    quorumFinding .unresolved counts = .unresolved := by
  cases counts with
  | none => rfl
  | some pair =>
    obtain ⟨total, present⟩ := pair
    simp [quorumFinding]

theorem unknownQuorumDoesNotImposeDuty
    (meeting person : EstablishedFact) :
    quorumDutyFinding meeting person .unresolved ≠ .adjournOrSuspendUntilQuorum := by
  cases meeting <;> cases person <;> decide

end ConstitutionPilot.Parliament
