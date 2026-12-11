import Lean

namespace IndianConstitution.RightsRemedies

-- ART 32 | PDF 50 | Part III enforcement, Supreme Court remedies, statutory delegation, and suspension; rights, appropriateness, statutory authority, and constitutional exceptions require inputs.

-- Operative provisions. Inputs refer to the specific proceeding, remedy, and
-- forum under assessment. The supplied text is the September 10, 2026 snapshot.
inductive Finding where
  | yes
  | no
  | evidenceGap
  | authorityPending
  | bothPending
  deriving DecidableEq, Repr

namespace Finding

def complement : Finding → Finding
  | .yes => .no
  | .no => .yes
  | unresolved => unresolved

def conj : Finding → Finding → Finding
  | .no, _ | _, .no => .no
  | .yes, result | result, .yes => result
  | .evidenceGap, .evidenceGap => .evidenceGap
  | .authorityPending, .authorityPending => .authorityPending
  | _, _ => .bothPending

def disj (left right : Finding) : Finding :=
  (left.complement.conj right.complement).complement

end Finding

-- Dates use a common ordinal-day scale. Both bounds include their endpoints.
structure DayBounds where
  earliest : Nat
  latest : Nat
  ordered : earliest ≤ latest

def DayBounds.reached (bounds : DayBounds) (day : Nat) : Finding :=
  if bounds.latest ≤ day then .yes
  else if day < bounds.earliest then .no
  else .evidenceGap

def DayBounds.notPassed (bounds : DayBounds) (day : Nat) : Finding :=
  if day ≤ bounds.earliest then .yes
  else if bounds.latest < day then .no
  else .evidenceGap

inductive EndDay where
  | bounded (lastActive : DayBounds)
  | noLastDay
  | unknown

structure Period where
  start : Option DayBounds
  finish : EndDay

-- Supply the first and last active days after resolving any legal rule about
-- commencement or expiry. An absent start records missing evidence.
def Period.includes (period : Period) (day : Nat) : Finding :=
  let begun := match period.start with
    | some bounds => bounds.reached day
    | none => .evidenceGap
  let continuing := match period.finish with
    | .bounded bounds => bounds.notPassed day
    | .noLastDay => .yes
    | .unknown => .evidenceGap
  begun.conj continuing

-- An incomplete record can still establish a positive finding through one entry.
structure Record (α : Type) where
  entries : List α
  exhaustive : Bool

def Record.anyFinding {α : Type} (record : Record α) (test : α → Finding) :
    Finding :=
  let fallback := if record.exhaustive then Finding.no else Finding.evidenceGap
  record.entries.foldr (fun entry result => (test entry).disj result) fallback

structure Enforcement where
  rightConferredByPartIII : Finding
  seeksEnforcement : Finding

def Enforcement.qualifies (facts : Enforcement) : Finding :=
  facts.rightConferredByPartIII.conj facts.seeksEnforcement

inductive Writ where
  | habeasCorpus
  | mandamus
  | prohibition
  | quoWarranto
  | certiorari
  | other (kind : String)
  deriving DecidableEq, BEq, Repr

inductive Power where
  | direction
  | order
  | writ (kind : Writ)
  deriving DecidableEq, BEq, Repr

-- Clause (4). A suspension counts only with a constitutional basis applicable
-- to the guarantee at issue, operative effect, and temporal coverage. The basis,
-- conditions, and scope of any exception come from the supplied assessment.
-- For example, Article 359(1) distinguishes an order covering specified
-- Part III rights from a proclamation alone, and excepts Articles 20 and 21.
-- This file does not decide the applicability of that or another provision.
structure Suspension where
  constitutionProvides : Finding
  operative : Finding
  coversThisGuarantee : Finding
  period : Period

def Suspension.applies (suspension : Suspension) (day : Nat) : Finding :=
  suspension.constitutionProvides.conj
    (suspension.operative.conj
      (suspension.coversThisGuarantee.conj (suspension.period.includes day)))

def suspensionInEffect (day : Nat) (record : Record Suspension) : Finding :=
  record.anyFinding (fun suspension => suspension.applies day)

-- Clause (1). The guarantee concerns moving the Supreme Court by appropriate
-- proceedings. Supply the assessment of procedural appropriateness separately
-- from the assessment of Part III enforcement.
def rightToMove (facts : Enforcement) (appropriateProceeding : Finding)
    (day : Nat) (suspensions : Record Suspension) : Finding :=
  facts.qualifies.conj
    (appropriateProceeding.conj (suspensionInEffect day suspensions).complement)

-- Clause (2). The requested power may be a direction, an order, or a writ.
-- The assessment is specific to the requested power. Authority pending can
-- represent a choice of appropriate relief still open to the Supreme Court.
-- This evaluates the power under the text, not whether a claim can proceed or
-- whether relief will be granted. A suspension of the clause (1) guarantee is
-- not itself modeled as erasing the Court's clause (2) power.
def supremeCourtPower (facts : Enforcement) (power : Power)
    (appropriateRelief : Power → Finding) : Finding :=
  facts.qualifies.conj (appropriateRelief power)

-- Clause (3). Each entry assesses a parliamentary law for the particular other
-- court. Scope can cover all powers, specified powers, or an uncertain grant.
-- Local limits are assessed for that court and exercise. The delegation analysis
-- leaves the Supreme Court's clause (1) and (2) functions independent.
structure Delegation where
  byParliamentByLaw : Finding
  empowersThisCourt : Finding
  scope : Power → Finding
  period : Period

def allPowers (_ : Power) : Finding := .yes

def onlyPowers (granted : List Power) (requested : Power) : Finding :=
  if granted.contains requested then .yes else .no

def Delegation.applies (grant : Delegation) (day : Nat) (power : Power) : Finding :=
  grant.byParliamentByLaw.conj
    (grant.empowersThisCourt.conj
      ((grant.period.includes day).conj (grant.scope power)))

def otherCourtPower (facts : Enforcement) (power : Power)
    (appropriateRelief : Power → Finding) (withinLocalLimits : Finding)
    (day : Nat) (laws : Record Delegation) : Finding :=
  facts.qualifies.conj
    ((appropriateRelief power).conj
      (withinLocalLimits.conj (laws.anyFinding (fun grant => grant.applies day power))))

-- Use one named result per genuine legal reading, with the same underlying
-- evidence. The flag marks differing outputs, not a finding of legal conflict.
-- Each alternative retains
-- its own evidence gaps or decisions left to an authority.
structure ReadingReport (α : Type) where
  first : String × α
  alternatives : List (String × α)
  disputed : Bool

def compareReadings {α : Type} [DecidableEq α] (first : String × α)
    (alternatives : List (String × α)) : ReadingReport α :=
  ⟨first, alternatives, alternatives.any (fun entry => decide (entry.2 ≠ first.2))⟩

-- Judicial notes and legislative history. The supplied page attaches none to
-- Article 32. The adjacent entries and their footnotes are outside this model.

-- Synthetic witnesses for Article 32.
private def enforcement : Enforcement := ⟨.yes, .yes⟩

private def window : Period :=
  ⟨some ⟨10, 12, by decide⟩, .bounded ⟨20, 20, by decide⟩⟩

private def suspension : Suspension := ⟨.yes, .yes, .yes, window⟩

-- The uncertain commencement changes the guarantee from yes through unknown
-- to no. The last active day is included and the following day is excluded.
example :
    let record : Record Suspension := ⟨[suspension], true⟩
    (rightToMove enforcement .yes 9 record,
     rightToMove enforcement .yes 10 record,
     rightToMove enforcement .yes 12 record,
     rightToMove enforcement .yes 20 record,
     rightToMove enforcement .yes 21 record) =
    (.yes, .evidenceGap, .no, .no, .yes) := by decide

example :
    rightToMove enforcement .yes 12 ⟨[], false⟩ = .evidenceGap ∧
    rightToMove enforcement .yes 12
      ⟨[{ suspension with constitutionProvides := .no }], true⟩ = .yes ∧
    rightToMove enforcement .no 12 ⟨[], true⟩ = .no := by decide

example :
    supremeCourtPower enforcement (.writ .certiorari) (fun _ => .authorityPending) =
      .authorityPending ∧
    supremeCourtPower enforcement (.writ .habeasCorpus) (fun _ => .no) = .no ∧
    supremeCourtPower ⟨.evidenceGap, .yes⟩ .direction (fun _ => .authorityPending) =
      .bothPending := by decide

example :
    let grant : Delegation := ⟨.yes, .yes, onlyPowers [.order], window⟩
    let laws : Record Delegation := ⟨[grant], true⟩
    let appropriate : Power → Finding := fun _ => .yes
    (otherCourtPower enforcement .order appropriate .yes 11 laws,
     otherCourtPower enforcement .order appropriate .yes 12 laws,
     otherCourtPower enforcement .order appropriate .no 12 laws,
     otherCourtPower enforcement .direction appropriate .yes 12 laws,
     otherCourtPower enforcement .direction appropriate .yes 12
       ⟨[{ grant with scope := allPowers }], true⟩,
     otherCourtPower enforcement .order appropriate .yes 12
       ⟨[{ grant with byParliamentByLaw := .no }], true⟩) =
    (.evidenceGap, .yes, .no, .no, .yes, .no) := by decide

example :
    let suspensions : Record Suspension := ⟨[], true⟩
    let report := compareReadings
      ("proceeding qualifies", rightToMove enforcement .yes 12 suspensions)
      [("proceeding falls outside the guarantee",
        rightToMove enforcement .no 12 suspensions)]
    report.disputed = true ∧ report.first.2 = .yes ∧
      report.alternatives.map Prod.snd = [.no] := by decide

-- A proven, in-scope exception can settle the result on an incomplete
-- inventory. A known out-of-scope order cannot establish a suspension.
example :
    (rightToMove enforcement .yes 12 ⟨[suspension], false⟩,
     rightToMove enforcement .yes 12
       ⟨[{ suspension with coversThisGuarantee := .no }], true⟩,
     rightToMove enforcement .yes 12
       ⟨[{ suspension with constitutionProvides := .authorityPending }], true⟩) =
    (.no, .yes, .authorityPending) := by decide

-- A matching power and grant are insufficient for a request outside Part III.
example :
    let facts : Enforcement := ⟨.no, .yes⟩
    let grant : Delegation := ⟨.yes, .yes, allPowers, window⟩
    (rightToMove facts .yes 12 ⟨[], false⟩,
     supremeCourtPower facts (.writ (.other "hypothetical")) (fun _ => .yes),
     otherCourtPower facts .order (fun _ => .yes) .yes 12 ⟨[grant], true⟩) =
    (.no, .no, .no) := by decide

end IndianConstitution.RightsRemedies
