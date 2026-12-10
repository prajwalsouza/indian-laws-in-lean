import Lean

/-!
Public WIP: source, scope and limits in SOURCES.md#gst.
Primary publication: https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=185
-/

namespace IndianConstitution.InterstateGoodsServicesTaxApportionment

-- ART 269A | PDF 185-186 | Inter-State GST, apportionment, fund exclusions and Parliament's classification power. Applicable laws, Council recommendations and transaction facts are inputs.
-- History (PDF 185, n. 5): Inserted by s. 9 of the One Hundred and First Amendment Act, 2016, effective 16 September 2016.
-- The recommendation linkage modeled below is specific to the text of 269A(1).
-- Mohit Minerals (2022), paras 81–82, describes that apportionment provision and
-- the statutory classification role. No general binding effect, decision on
-- validity, or actual rate follows from this structural model. For 366(26B),
-- caller-supplied State identifiers may include qualifying Union territories.

inductive Fact where
  | yes
  | no
  | unknown
  deriving DecidableEq

def Fact.conj : Fact → Fact → Fact
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def Fact.disj : Fact → Fact → Fact
  | .yes, _ => .yes
  | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

/-- Both endpoints are included. Callers supply bounds supported by the evidence. -/
structure Bounds where
  lower : Nat
  upper : Nat
  ordered : lower ≤ upper
  deriving DecidableEq

def Bounds.exact (n : Nat) : Bounds := ⟨n, n, Nat.le_refl n⟩

def Bounds.atLeast (b : Bounds) (threshold : Nat) : Fact :=
  if threshold ≤ b.lower then .yes
  else if b.upper < threshold then .no
  else .unknown

-- Dates are valid civil dates encoded as YYYYMMDD. The input date is the date
-- legally relevant to the particular assessment. The text supplies the insertion date.
def commencement : Nat := 20160916

def inForce (date : Option Bounds) : Fact :=
  match date with
  | none => .unknown
  | some dates => dates.atLeast commencement

/-- Use alternatives for competing legal readings of the same evidence.
    An evidence gap within one reading remains an unknown result. -/
inductive Resolution (α : Type) where
  | common (result : α)
  | disputed (first second : α)
  deriving DecidableEq

def compareReadings {α : Type} [DecidableEq α] (first second : α) : Resolution α :=
  if first = second then .common first else .disputed first second

inductive LegislativeInput (α : Type) where
  | evidenceGap
  | noApplicableLaw
  | applicableLaw (application : α)

inductive SupplyKind where
  | goods
  | services
  | both
  | outside
  | unverified

def SupplyKind.covered : SupplyKind → Fact
  | .goods => .yes
  | .services => .yes
  | .both => .yes
  | .outside => .no
  | .unverified => .unknown

structure SupplyFacts where
  kind : SupplyKind
  duringImportIntoIndia : Fact
  independentlyEstablishedInterstate : Fact := .unknown

-- (5) Parliament may legislate on either determination. A missing law record
-- and an established absence of applicable principles are distinct inputs.
-- Place identifiers and the outcomes of applying statutory principles come
-- from the caller. The power itself supplies neither determination.
structure ClassificationPrinciples where
  place : LegislativeInput (Option Nat) := .evidenceGap
  interstate : LegislativeInput Fact := .evidenceGap

def parliamentMayFormulatePrinciples (date : Option Bounds) : Fact :=
  inForce date

inductive PlaceResult where
  | beforeCommencement
  | evidenceGap
  | noApplicablePrinciples
  | determined (place : Nat)
  deriving DecidableEq

def placeUnderClauseFive (date : Option Bounds)
    (principles : ClassificationPrinciples) : PlaceResult :=
  match parliamentMayFormulatePrinciples date with
  | .no => .beforeCommencement
  | .unknown => .evidenceGap
  | .yes =>
    match principles.place with
    | .evidenceGap => .evidenceGap
    | .noApplicableLaw => .noApplicablePrinciples
    | .applicableLaw none => .evidenceGap
    | .applicableLaw (some place) => .determined place

-- (1), Explanation. Import into India suffices for classification under (1).
-- The deeming rule supplies no place of supply. For ordinary classification,
-- an independently established finding can be used when no law application
-- is supplied. The caller must establish that finding independently.
def interstateForClauseOne (supply : SupplyFacts)
    (principles : ClassificationPrinciples) : Fact :=
  let ordinary :=
    match principles.interstate with
    | .applicableLaw result => result
    | .evidenceGap => supply.independentlyEstablishedInterstate
    | .noApplicableLaw => supply.independentlyEstablishedInterstate
  supply.kind.covered.conj (supply.duringImportIntoIndia.disj ordinary)

structure TaxCase where
  date : Option Bounds
  supply : SupplyFacts
  isGSTOnSupply : Fact

def clauseOneApplies (tax : TaxCase) (principles : ClassificationPrinciples) : Fact :=
  (inForce tax.date).conj
    (tax.isGSTOnSupply.conj (interstateForClauseOne tax.supply principles))

-- (1) The Government of India has both the levy and collection duties.
-- Actual chargeability facts and rates are inputs outside this article.
inductive LevyAndCollection where
  | governmentOfIndia
  | outsideClauseOne
  | undetermined
  deriving DecidableEq

def levyAndCollection (tax : TaxCase)
    (principles : ClassificationPrinciples) : LevyAndCollection :=
  match clauseOneApplies tax principles with
  | .yes => .governmentOfIndia
  | .no => .outsideClauseOne
  | .unknown => .undetermined

inductive Recipient where
  | union
  | state (id : Nat)

-- (1) For this tax, the supplied Parliamentary law gives the apportionment
-- amounts, in a common unit. Its basis in GST Council recommendations is a
-- separate finding, not a judgment on any law's validity. Each returned
-- interval applies to the queried recipient, not a sum across recipients.
structure ApportionmentLaw where
  onCouncilRecommendations : Fact
  amountFor : Recipient → Option Bounds

inductive ShareResult where
  | outsideClauseOne
  | evidenceGap
  | mannerLeftToParliament
  | recommendationConditionUnmet
  | prescribed (amount : Bounds)
  deriving DecidableEq

def apportionedShare (tax : TaxCase) (principles : ClassificationPrinciples)
    (manner : LegislativeInput ApportionmentLaw) (recipient : Recipient) : ShareResult :=
  match clauseOneApplies tax principles with
  | .no => .outsideClauseOne
  | .unknown => .evidenceGap
  | .yes =>
    match manner with
    | .evidenceGap => .evidenceGap
    | .noApplicableLaw => .mannerLeftToParliament
    | .applicableLaw law =>
      match law.onCouncilRecommendations with
      | .no => .recommendationConditionUnmet
      | .unknown => .evidenceGap
      | .yes =>
        match law.amountFor recipient with
        | none => .evidenceGap
        | some amount => .prescribed amount

-- (2)-(4) Each record concerns the same identified amount or portion.
-- The 246A labels record provenance and payment destination as supplied facts.
inductive TaxHead where
  | clauseOne
  | state246A (state : Nat)
  | other
  | unverified

def TaxHead.isClauseOne : TaxHead → Fact
  | .clauseOne => .yes
  | .unverified => .unknown
  | _ => .no

def TaxHead.isState246A : TaxHead → Fact
  | .state246A _ => .yes
  | .unverified => .unknown
  | _ => .no

def TaxHead.isTaxOfState (head : TaxHead) (state : Nat) : Fact :=
  match head with
  | .state246A source => if source = state then .yes else .no
  | .unverified => .unknown
  | _ => .no

structure AmountFacts where
  apportionedToStateUnderClauseOne : Fact
  collectedAs : TaxHead
  -- `other` includes an amount established to be unused for tax payment.
  usedForPaymentOf : TaxHead

inductive ConsolidatedFund where
  | india
  | state (id : Nat)

/-- The result answers whether Article 269A requires exclusion from the fund.
    Fund membership may depend on provisions beyond this article. -/
def fundExclusion (date : Option Bounds) (amount : AmountFacts)
    (fund : ConsolidatedFund) : Fact :=
  (inForce date).conj (
    match fund with
    | .india =>
      -- (2) State apportionment, or (3) clause (1) collections used for State tax.
      amount.apportionedToStateUnderClauseOne.disj
        (amount.collectedAs.isClauseOne.conj amount.usedForPaymentOf.isState246A)
    | .state state =>
      -- (4) This State's collections used to pay clause (1) tax.
      (amount.collectedAs.isTaxOfState state).conj amount.usedForPaymentOf.isClauseOne)

private def firstDay : Option Bounds := some (Bounds.exact 20160916)

-- Import classification does not establish place of supply or chargeability.
example :
    interstateForClauseOne ⟨.services, .yes, .unknown⟩ {} = .yes ∧
    placeUnderClauseFive firstDay {} = .evidenceGap ∧
    levyAndCollection ⟨firstDay, ⟨.services, .yes, .unknown⟩, .unknown⟩ {} = .undetermined :=
  by decide

private def importedGST : TaxCase :=
  ⟨firstDay, ⟨.both, .yes, .no⟩, .yes⟩

-- The commencement date is included. An interval crossing it changes the answer.
example :
    levyAndCollection importedGST {} = .governmentOfIndia ∧
    levyAndCollection { importedGST with date := some (Bounds.exact 20160915) } {} =
      .outsideClauseOne ∧
    levyAndCollection { importedGST with date := some ⟨20160915, 20160916, by decide⟩ } {} =
      .undetermined := by decide

-- Synthetic alternative applications of supplied principles to the same facts.
example :
    let domestic := { importedGST with supply := ⟨.goods, .no, .unknown⟩ }
    let first : ClassificationPrinciples := { interstate := .applicableLaw .yes }
    let second : ClassificationPrinciples := { interstate := .applicableLaw .no }
    compareReadings (levyAndCollection domestic first) (levyAndCollection domestic second) =
      .disputed .governmentOfIndia .outsideClauseOne ∧
    compareReadings (levyAndCollection importedGST first) (levyAndCollection importedGST second) =
      .common .governmentOfIndia := by decide

example :
    placeUnderClauseFive firstDay {} = .evidenceGap ∧
    placeUnderClauseFive firstDay { place := .noApplicableLaw } = .noApplicablePrinciples ∧
    placeUnderClauseFive firstDay { place := .applicableLaw (some 7) } = .determined 7 :=
  by decide

example :
    let bounds : Bounds := ⟨4, 6, by decide⟩
    let law : ApportionmentLaw := ⟨.yes, fun _ => some bounds⟩
    apportionedShare importedGST {} (.applicableLaw law) (.state 7) = .prescribed bounds ∧
    apportionedShare importedGST {} .noApplicableLaw .union = .mannerLeftToParliament ∧
    apportionedShare importedGST {} .evidenceGap .union = .evidenceGap ∧
    apportionedShare importedGST {}
      (.applicableLaw { law with onCouncilRecommendations := .no }) .union =
      .recommendationConditionUnmet ∧
    bounds.atLeast 4 = .yes ∧ bounds.atLeast 6 = .unknown ∧ bounds.atLeast 7 = .no :=
  by decide

example :
    let apportioned : AmountFacts := ⟨.yes, .unverified, .unverified⟩
    let toState : AmountFacts := ⟨.no, .clauseOne, .state246A 7⟩
    let fromState : AmountFacts := ⟨.no, .state246A 7, .clauseOne⟩
    fundExclusion firstDay apportioned .india = .yes ∧
    fundExclusion firstDay toState .india = .yes ∧
    fundExclusion firstDay toState (.state 7) = .no ∧
    fundExclusion firstDay fromState (.state 7) = .yes ∧
    fundExclusion firstDay fromState (.state 8) = .no ∧
    fundExclusion firstDay { fromState with usedForPaymentOf := .unverified } (.state 7) =
      .unknown := by decide

end IndianConstitution.InterstateGoodsServicesTaxApportionment
