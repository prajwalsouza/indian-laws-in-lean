import Lean

namespace IndianConstitution.CitizenshipMigration

/-!
Article 7 only. Source: Legislative Department Constitution, 10 September 2026,
physical PDF pages 35 and 36. Historical conditional findings, not present citizenship.
Migration classification and a linked authorized return are supplied evidence.
-/

inductive Finding where
  | yes | no | unknown
  deriving DecidableEq

def Finding.both : Finding → Finding → Finding
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

structure ReturnPermit where
  /-- This return is by the SAME person AFTER the qualifying outward migration
  currently assessed under Article7, not an unrelated return in their history. -/
  samePersonReturnedAfterThisQualifyingMigration : Finding
  returnedToIndiaUnderPermit : Finding
  resettlementOrPermanentReturn : Finding
  issuedByOrUnderAuthorityOfLaw : Finding

def ReturnPermit.qualifies (p : ReturnPermit) : Finding :=
  p.samePersonReturnedAfterThisQualifyingMigration.both <|
    p.returnedToIndiaUnderPermit.both <|
    p.resettlementOrPermanentReturn.both p.issuedByOrUnderAuthorityOfLaw

structure ReturnHistory where
  returns : List ReturnPermit
  /-- Covers every potentially qualifying return for this person/migration
  through the assessment. Incomplete history cannot establish absence. -/
  completeThroughAssessment : Bool

/-- One established linked return suffices. Rejecting a selected earlier return
alone does not exclude other possible later qualifying returns. -/
def ReturnHistory.qualifyingReturn (history : ReturnHistory) : Finding :=
  history.returns.foldr
    (fun p rest => match p.qualifies, rest with
      | .yes, _ | _, .yes => .yes
      | .no, .no => .no
      | _, _ => .unknown)
    (if history.completeThroughAssessment then .no else .unknown)

inductive Article7Effect where
  | exclusionNotTriggered
  | excludesDespiteArticles5And6
  | exceptionWithDeemedLateArticle6b
  | unresolved
  deriving DecidableEq

/-- Article 7, including its proviso continuing on physical p. 36.
An established exception supplies Article 6(b)'s late route only; it does not
supply ancestry, registration or citizenship. -/
def article7 (qualifyingMigrationToPakistan : Finding) (day : Option Nat)
    (history : ReturnHistory) : Article7Effect :=
  let afterMarch1 := match day with
    | none => Finding.unknown
    | some day => if 19470301 < day then Finding.yes else Finding.no
  match qualifyingMigrationToPakistan.both afterMarch1 with
  | .no => .exclusionNotTriggered
  | .unknown => .unresolved
  | .yes => match history.qualifyingReturn with
    | .yes => .exceptionWithDeemedLateArticle6b
    | .no => .excludesDespiteArticles5And6
    | .unknown => .unresolved

end IndianConstitution.CitizenshipMigration
