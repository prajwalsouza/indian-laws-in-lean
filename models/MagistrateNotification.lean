import Lean

/-!
Public WIP: source, scope and limits in SOURCES.md#magistrates.
Primary publication: https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=141
-/

namespace IndianConstitution.MagistrateNotification

inductive Finding where
  | no | yes | unknown
  deriving DecidableEq, Repr

def allRequired : List Finding → Finding
  | [] => .yes
  | .no :: _ => .no
  | .yes :: more => allRequired more
  | .unknown :: more => if allRequired more = .no then .no else .unknown

inductive NotificationTerm where
  | unchanged | excepted | appliesWithModification
  deriving DecidableEq, Repr

inductive Result where
  | noExtensionThroughArticle237 | sameAsStateJudicialService
  | modifiedAsSpecified | excludedByNotification | insufficientEvidence
  deriving DecidableEq, Repr

-- ART 237 | PDF 141 | This is an extension through one evidenced notification,
-- not a statement that all magistrates enter the judicial service.
structure Assessment where
  governorOfRelevantStateIssued : Finding
  publicNotification : Finding
  instrumentInForce : Finding
  classOfMagistratesInThatStateIncluded : Finding
  earlierProvisionOfThisChapterOrRuleUnderIt : Finding
  appliesToStateJudicialServiceAsComparator : Finding
  fixedEffectiveDate : Option Nat
  assessmentDate : Option Nat
  termForThisApplication : Option NotificationTerm
  deriving Repr

def effectiveOn (effect assessment : Option Nat) : Finding :=
  match effect, assessment with
  | some start, some now => if start ≤ now then .yes else .no
  | _, _ => .unknown

def assess (a : Assessment) : Result :=
  match allRequired [a.governorOfRelevantStateIssued, a.publicNotification,
      a.instrumentInForce, a.classOfMagistratesInThatStateIncluded,
      a.earlierProvisionOfThisChapterOrRuleUnderIt, a.appliesToStateJudicialServiceAsComparator,
      effectiveOn a.fixedEffectiveDate a.assessmentDate] with
  | .no => .noExtensionThroughArticle237
  | .unknown => .insufficientEvidence
  | .yes =>
    match a.termForThisApplication with
    | some .unchanged => .sameAsStateJudicialService
    | some .excepted => .excludedByNotification
    | some .appliesWithModification => .modifiedAsSpecified
    | none => .insufficientEvidence

private def covered : Assessment := ⟨.yes,.yes,.yes,.yes,.yes,.yes,some 10,some 10,some .unchanged⟩

example : assess covered = .sameAsStateJudicialService := by decide
example : assess {covered with assessmentDate := some 9} = .noExtensionThroughArticle237 := by decide
example : assess {covered with fixedEffectiveDate := none} = .insufficientEvidence := by decide
example : assess {covered with governorOfRelevantStateIssued := .no} = .noExtensionThroughArticle237 := by decide
example : assess {covered with publicNotification := .no} = .noExtensionThroughArticle237 := by decide
example : assess {covered with instrumentInForce := .unknown} = .insufficientEvidence := by decide
example : assess {covered with classOfMagistratesInThatStateIncluded := .no} = .noExtensionThroughArticle237 := by decide
example : assess {covered with earlierProvisionOfThisChapterOrRuleUnderIt := .no} = .noExtensionThroughArticle237 := by decide
example : assess {covered with appliesToStateJudicialServiceAsComparator := .no} = .noExtensionThroughArticle237 := by decide
example : assess {covered with termForThisApplication := some .excepted} = .excludedByNotification := by decide
example : assess {covered with termForThisApplication := some .appliesWithModification} = .modifiedAsSpecified := by decide
example : assess {covered with termForThisApplication := none} = .insufficientEvidence := by decide

end IndianConstitution.MagistrateNotification
