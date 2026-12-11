import Lean

namespace IndianConstitution.UntouchabilityTitles

/- Source: Constitution of India as on 10 September 2026, printed p. 9 (PDF p. 40).
https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=40
This is a conditional text model, not an opinion on any actual case. Article 394
gives the general commencement date for these articles (26 January 1950).
The windows are supplied inputs. Case-specific classifications, judicial
interpretation, offences under other law, and punishment are not inferred.
-/

inductive Finding where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

namespace Finding

def neg : Finding → Finding
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

def conj : Finding → Finding → Finding
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def disj : Finding → Finding → Finding
  | .yes, _ | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

end Finding

-- All instants use a common ordered scale supplied by the case. Both bounds
-- are inclusive. `none` is missing time evidence.
structure Bounds where
  lower : Nat
  upper : Nat
  ordered : lower ≤ upper

def Bounds.exact (n : Nat) : Bounds := ⟨n, n, Nat.le_refl n⟩

def atOrBefore : Option Bounds → Option Bounds → Finding
  | some a, some b =>
      if a.upper ≤ b.lower then .yes
      else if b.upper < a.lower then .no
      else .unknown
  | _, _ => .unknown

inductive WindowEnd where
  | openEnded
  | firstInactive (bound : Bounds)
  | unknown

-- A window starts at its first active instant and excludes its first inactive
-- instant. The legal effect dates are supplied inputs, including for consent.
structure Window where
  firstActive : Option Bounds := none
  ending : WindowEnd := .unknown

def Window.activeAt (window : Window) (instant : Option Bounds) : Finding :=
  let hasBegun := atOrBefore window.firstActive instant
  let hasNotEnded :=
    match window.ending with
    | .openEnded => Finding.yes
    | .firstInactive bound => (atOrBefore (some bound) instant).neg
    | .unknown => Finding.unknown
  hasBegun.conj hasNotEnded

structure Assessment where
  alternatives : List (String × Finding)
  answer : Finding
  disputed : Bool
  hasEvidenceGap : Bool
  deriving Repr

-- Compare the same question under supplied legal readings. Disagreement in
-- reported findings and missing evidence are tracked independently. The
-- alternatives show whether a dispute includes opposing definite findings.
def assess {α : Type} (evaluate : α → Finding) (first : String × α)
    (others : List (String × α) := []) : Assessment :=
  let initial := evaluate first.2
  let rest := others.map fun (name, reading) => (name, evaluate reading)
  let alternatives := (first.1, initial) :: rest
  let disputed := rest.any fun result => result.2 != initial
  { alternatives := alternatives
    answer := if disputed then .unknown else initial
    disputed := disputed
    hasEvidenceGap := alternatives.any fun result => result.2 == .unknown }

-- ART 17 | PDF 40 | Abolition, practice and disability enforcement; meaning and punishment law unresolved
namespace Art17

-- The operative text abolishes Untouchability. Practice in any form and
-- enforcement of a resulting disability have distinct constitutional effects.
-- The extract supplies neither classification criteria nor the punishment law.
-- Judicial notes and history are separate. No Article 17 note is supplied.

structure Facts where
  practiceTime : Option Bounds := none
  practiceOccurred : Finding := .unknown
  enforcementTime : Option Bounds := none
  disabilityEnforced : Finding := .unknown

structure Reading where
  operative : Window := {}
  practiceIsUntouchability : Finding := .unknown
  disabilityArisesFromUntouchability : Finding := .unknown
  punishmentLawAppliesToEnforcement : Finding := .unknown

structure Effects where
  abolitionInEffectAtPracticeTime : Finding
  abolitionInEffectAtEnforcementTime : Finding
  practiceForbidden : Finding
  enforcementOffence : Finding
  applicablePunishmentLaw : Finding
  deriving DecidableEq, Repr

-- The offence finding follows from the Constitution. The last field asks
-- whether a governing punishment law is established for that offence.
def evaluate (facts : Facts) (reading : Reading) : Effects :=
  let atPractice := reading.operative.activeAt facts.practiceTime
  let atEnforcement := reading.operative.activeAt facts.enforcementTime
  let offence := atEnforcement.conj
    (facts.disabilityEnforced.conj reading.disabilityArisesFromUntouchability)
  { abolitionInEffectAtPracticeTime := atPractice
    abolitionInEffectAtEnforcementTime := atEnforcement
    practiceForbidden := atPractice.conj
      (facts.practiceOccurred.conj reading.practiceIsUntouchability)
    enforcementOffence := offence
    applicablePunishmentLaw := offence.conj reading.punishmentLawAppliesToEnforcement }

-- The instants and classifications in the examples are hypothetical.
private def commencement : Window := ⟨some (Bounds.exact 10), .openEnded⟩

private def enforcement : Facts :=
  { practiceOccurred := .no
    enforcementTime := some (Bounds.exact 10)
    disabilityEnforced := .yes }

private def covered : Reading :=
  { operative := commencement, disabilityArisesFromUntouchability := .yes }

example :
    (evaluate enforcement covered).practiceForbidden = .no ∧
    (evaluate enforcement covered).enforcementOffence = .yes ∧
    (evaluate enforcement covered).applicablePunishmentLaw = .unknown := by decide

example :
    (evaluate { enforcement with enforcementTime := some (Bounds.exact 9) }
      covered).enforcementOffence = .no ∧
    (evaluate { enforcement with enforcementTime := some ⟨9, 10, by decide⟩ }
      covered).enforcementOffence = .unknown := by decide

example :
    let result := assess (fun r => (evaluate enforcement r).enforcementOffence)
      ("disability covered", covered)
      [("disability outside the term",
        { covered with disabilityArisesFromUntouchability := .no })]
    result.alternatives = [("disability covered", .yes), ("disability outside the term", .no)] ∧
      result.disputed = true ∧ result.hasEvidenceGap = false := by decide

end Art17

-- ART 18 | PDF 40 | Conferral and foreign acceptance; classifications, tenure and Presidential consent unresolved
namespace Art18

-- Each result concerns the prohibition of the given act under its own clause.
-- Title, distinction, State and office classifications are supplied for each
-- reading. Citizenship is assessed at acceptance. The extract gives no calendar
-- dates, consent criteria or decision procedure.
-- Judicial notes and history are separate. No Article 18 note is supplied.

structure Conferral where
  instant : Option Bounds := none
  occurred : Finding := .unknown
  byState : Finding := .unknown
  isTitle : Finding := .unknown
  militaryDistinction : Finding := .unknown
  academicDistinction : Finding := .unknown

-- Clause (1). The military and academic exceptions attach to State conferral.
def clause1 (operative : Window) (c : Conferral) : Finding :=
  let exception := c.militaryDistinction.disj c.academicDistinction
  (operative.activeAt c.instant).conj
    (c.occurred.conj (c.byState.conj (c.isTitle.conj exception.neg)))

structure OfficeTenure where
  tenure : Window := {}
  underState : Finding := .unknown
  ofProfit : Finding := .unknown
  ofTrust : Finding := .unknown

def OfficeTenure.qualifiesAt (office : OfficeTenure) (instant : Option Bounds) : Finding :=
  (office.tenure.activeAt instant).conj
    (office.underState.conj (office.ofProfit.disj office.ofTrust))

-- Consent concerns this recipient and item. Only legally effective consent
-- from the President counts. Refusal, a pending request, and established
-- absence each record that no effective grant covers this acceptance.
-- An incomplete grant record preserves uncertainty outside known windows.
inductive PresidentialConsent where
  | grants (effectiveWindows : List Window) (recordComplete : Bool)
  | refused
  | pending
  | absent
  | unknown

private def anyAt {α : Type} (entries : List α) (recordComplete : Bool)
    (qualifies : α → Finding) : Finding :=
  entries.foldr (fun entry result => (qualifies entry).disj result)
    (if recordComplete then .no else .unknown)

def PresidentialConsent.effectiveAt (consent : PresidentialConsent)
    (instant : Option Bounds) : Finding :=
  match consent with
  | .grants windows complete => anyAt windows complete fun window => window.activeAt instant
  | .refused | .pending | .absent => .no
  | .unknown => .unknown

structure Acceptance where
  instant : Option Bounds := none
  occurred : Finding := .unknown
  indianCitizen : Finding := .unknown
  offices : List OfficeTenure := []
  officeRecordComplete : Bool := false
  fromForeignState : Finding := .unknown
  underForeignState : Finding := .unknown
  isTitle : Finding := .unknown
  isPresent : Finding := .unknown
  isEmolument : Finding := .unknown
  isOffice : Finding := .unknown
  consent : PresidentialConsent := .unknown

structure AcceptanceEffects where
  clause2 : Finding
  clause3 : Finding
  clause4 : Finding
  deriving DecidableEq, Repr

def evaluateAcceptance (operative : Window) (a : Acceptance) : AcceptanceEffects :=
  let accepted := (operative.activeAt a.instant).conj a.occurred
  let foreignTitle := a.fromForeignState.conj a.isTitle
  let holdsOffice := anyAt a.offices a.officeRecordComplete
    fun office => office.qualifiesAt a.instant
  let withoutConsent := (a.consent.effectiveAt a.instant).neg
  let coveredItem := a.isPresent.disj (a.isEmolument.disj a.isOffice)
  let foreignSource := a.fromForeignState.disj a.underForeignState
  { -- Clause (2) applies to citizens irrespective of office or consent.
    clause2 := accepted.conj (a.indianCitizen.conj foreignTitle)
    -- Clause (3) requires noncitizenship and concurrent qualifying tenure.
    clause3 := accepted.conj
      (a.indianCitizen.neg.conj (holdsOffice.conj (foreignTitle.conj withoutConsent)))
    -- Clause (4) covers any holder. Its source test also includes acceptance
    -- under a foreign State.
    clause4 := accepted.conj
      (holdsOffice.conj (foreignSource.conj (coveredItem.conj withoutConsent))) }

private def since (n : Nat) : Window := ⟨some (Bounds.exact n), .openEnded⟩

private def operativeForTests : Window := since 0

example :
    let title : Conferral :=
      { instant := some (Bounds.exact 10), occurred := .yes, byState := .yes
        isTitle := .yes, militaryDistinction := .no, academicDistinction := .no }
    clause1 operativeForTests title = .yes ∧
    clause1 operativeForTests { title with militaryDistinction := .yes } = .no ∧
    clause1 operativeForTests { title with academicDistinction := .yes } = .no ∧
    clause1 operativeForTests { title with byState := .no } = .no := by decide

private def trustOffice : OfficeTenure :=
  { tenure := ⟨some (Bounds.exact 10), .firstInactive (Bounds.exact 12)⟩
    underState := .yes, ofProfit := .no, ofTrust := .yes }

private def foreignTitleAtTen : Acceptance :=
  { instant := some (Bounds.exact 10), occurred := .yes, indianCitizen := .no
    offices := [trustOffice], officeRecordComplete := true
    fromForeignState := .yes, isTitle := .yes, consent := .absent }

example :
    let evaluate := evaluateAcceptance operativeForTests
    (evaluate foreignTitleAtTen).clause3 = .yes ∧
    (evaluate { foreignTitleAtTen with instant := some ⟨9, 10, by decide⟩ }).clause3 =
      .unknown ∧
    (evaluate { foreignTitleAtTen with instant := some (Bounds.exact 12) }).clause3 =
      .no ∧
    (evaluate { foreignTitleAtTen with consent := .unknown }).clause3 = .unknown := by
  decide

example :
    let evaluate := evaluateAcceptance operativeForTests
    let withGrant : Acceptance := { foreignTitleAtTen with consent := .grants [since 10] true }
    (evaluate withGrant).clause3 = .no ∧
    (evaluate { withGrant with consent := .grants [since 11] true }).clause3 = .yes ∧
    (evaluate { withGrant with indianCitizen := .yes }).clause2 = .yes ∧
    (evaluate { withGrant with indianCitizen := .yes }).clause3 = .no := by decide

example :
    let evaluate := evaluateAcceptance operativeForTests
    let underForeignState : Acceptance :=
      { foreignTitleAtTen with
        indianCitizen := .yes, fromForeignState := .no, underForeignState := .yes
        isPresent := .yes }
    (evaluate underForeignState).clause2 = .no ∧
    (evaluate underForeignState).clause4 = .yes ∧
    (evaluate { underForeignState with consent := .grants [since 10] true }).clause4 = .no ∧
    (evaluate { underForeignState with offices := [] }).clause4 = .no ∧
    (evaluate { underForeignState with offices := [], officeRecordComplete := false }).clause4 =
      .unknown := by decide


example :
    let emolument : Acceptance :=
      { foreignTitleAtTen with
        isTitle := .no, isPresent := .no, isEmolument := .yes, isOffice := .no }
    let foreignOffice := { emolument with isEmolument := .no, isOffice := .yes }
    let evaluate := evaluateAcceptance operativeForTests
    (evaluate emolument).clause4 = .yes ∧
    (evaluate foreignOffice).clause4 = .yes ∧
    (evaluate { foreignOffice with consent := .pending }).clause4 = .yes ∧
    (evaluate { foreignOffice with consent := .unknown }).clause4 = .unknown ∧
    (evaluate { foreignOffice with fromForeignState := .no, underForeignState := .no }).clause4 =
      .no := by decide

end Art18

end IndianConstitution.UntouchabilityTitles
