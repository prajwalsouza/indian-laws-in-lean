import Lean

namespace IndianConstitution.EstateAndScheduleProtections

/- An open question can reflect missing evidence, an authority's unresolved
   decision, or both. A known negative requires affirmative support. -/
inductive Fact where
  | yes
  | no
  | evidenceGap
  | authorityPending
  | mixed
  deriving DecidableEq, Repr

def Fact.negate : Fact → Fact
  | .yes => .no
  | .no => .yes
  | unresolved => unresolved

def Fact.both : Fact → Fact → Fact
  | .no, _ => .no
  | _, .no => .no
  | .yes, value => value
  | value, .yes => value
  | .evidenceGap, .evidenceGap => .evidenceGap
  | .authorityPending, .authorityPending => .authorityPending
  | _, _ => .mixed

def Fact.either (left right : Fact) : Fact :=
  (left.negate.both right.negate).negate

def Fact.all (facts : List Fact) : Fact :=
  facts.foldr Fact.both .yes

def Fact.any (facts : List Fact) : Fact :=
  facts.foldr Fact.either .no

inductive ReadingResult where
  | agreed (answer : Fact)
  | disputed (firstReading secondReading : Fact)
  deriving DecidableEq, Repr

def compareReadings (firstReading secondReading : Fact) : ReadingResult :=
  if firstReading = secondReading then .agreed firstReading
  else .disputed firstReading secondReading

/- Bounds are inclusive. An absent upper endpoint leaves the upper bound open.
   Compare quantities measured on the same scale. Inconsistent bounds give an
   evidence gap. Overlapping ranges may need evidence of a joint comparison. -/
structure Bounds where
  lower : Nat
  upper : Option Nat
  deriving Repr

def Bounds.exact (value : Nat) : Bounds :=
  ⟨value, some value⟩

def Bounds.valid (value : Bounds) : Bool :=
  match value.upper with
  | none => true
  | some upper => decide (value.lower ≤ upper)

def Bounds.atLeast (actual minimum : Bounds) : Fact :=
  if !actual.valid || !minimum.valid then .evidenceGap
  else if minimum.upper.any (fun upper => decide (upper ≤ actual.lower)) then .yes
  else if actual.upper.any (fun upper => decide (upper < minimum.lower)) then .no
  else .evidenceGap

-- Dates are supplied as valid calendar dates encoded YYYYMMDD.
inductive TimedAction where
  | occurred (date : Bounds)
  | absentByAssessment
  | unverified
  | decisionOpen
  deriving Repr

def TimedAction.byDate (action : TimedAction) (assessment : Bounds) : Fact :=
  match action with
  | .occurred date => assessment.atLeast date
  | .absentByAssessment => .no
  | .unverified => .evidenceGap
  | .decisionOpen => .authorityPending

-- Each ground covers inconsistency with, taking away, or abridgment of a right.
inductive RightsGround where
  | article14
  | article19
  | formerArticle31
  | otherPartIII
  | outsidePartIII
  | unverified
  deriving Repr

-- ART 31A | PDF 47–49 | Listed laws, State assent and acquisition compensation; local tenures, applicable ceilings, and valuation evidence

/- Operative text, clause (2)(a). The local tenure law supplies the ordinary
   meaning, including an equivalent local term. The listed inclusions are
   independent routes. For (iii), supply the purpose for which the land is held
   or let, including for waste land, forest land, pasture, and qualifying sites
   occupied by cultivators, agricultural labourers, or village artisans. -/
inductive Grant31A where
  | jagir
  | inam
  | muafi
  | similarGrant
  | other
  deriving Repr

inductive JanmamRegion31A where
  | tamilNadu
  | keralam
  | elsewhere
  deriving Repr

structure EstateFacts31A where
  estateOrEquivalentUnderLocalTenureLaw : Fact
  grant : Option Grant31A
  janmamRight : Fact
  janmamRegion : Option JanmamRegion31A
  heldUnderRyotwariSettlement : Fact
  heldOrLetForAgriculture : Fact
  heldOrLetForAncillaryPurpose : Fact
  deriving Repr

def Grant31A.qualifies : Option Grant31A → Fact
  | none => .evidenceGap
  | some .other => .no
  | some _ => .yes

def JanmamRegion31A.qualifies : Option JanmamRegion31A → Fact
  | none => .evidenceGap
  | some .elsewhere => .no
  | some _ => .yes

def EstateFacts31A.qualifies (facts : EstateFacts31A) : Fact :=
  Fact.any [
    facts.estateOrEquivalentUnderLocalTenureLaw,
    Grant31A.qualifies facts.grant,
    facts.janmamRight.both (JanmamRegion31A.qualifies facts.janmamRegion),
    facts.heldUnderRyotwariSettlement,
    facts.heldOrLetForAgriculture,
    facts.heldOrLetForAncillaryPurpose
  ]

-- Clause (2)(b) is inclusive. Supply the connection to the particular estate.
inductive EstateHolder31A where
  | proprietor
  | subProprietor
  | underProprietor
  | tenureHolder
  | raiyat
  | underRaiyat
  | otherIntermediary
  | other
  deriving Repr

structure EstateRight31A where
  relatesToEstate : Fact
  holder : Option EstateHolder31A
  vestsInHolder : Fact
  landRevenueRightOrPrivilege : Fact
  otherwiseRecognizedAsEstateRight : Fact
  deriving Repr

def EstateHolder31A.qualifies : Option EstateHolder31A → Fact
  | none => .evidenceGap
  | some .other => .no
  | some _ => .yes

def EstateRight31A.qualifies (right : EstateRight31A) (estate : EstateFacts31A) : Fact :=
  Fact.all [
    estate.qualifies,
    right.relatesToEstate,
    Fact.any [
      right.vestsInHolder.both (EstateHolder31A.qualifies right.holder),
      right.landRevenueRightOrPrivilege,
      right.otherwiseRecognizedAsEstateRight
    ]
  ]

inductive RightsChange31A where
  | extinguishment
  | modification
  deriving Repr

inductive CorporateRight31A where
  | managingAgent
  | secretaryAndTreasurer
  | managingDirector
  | director
  | manager
  | shareholderVoting
  deriving Repr

inductive MineralInstrument31A where
  | agreement
  | lease
  | licence
  deriving Repr

inductive MineralPurpose31A where
  | searchForMineral
  | winMineral
  | searchForMineralOil
  | winMineralOil
  deriving Repr

inductive MineralInstrumentEnding31A where
  | prematureTermination
  | cancellation
  deriving Repr

/- Clause (1)(a)–(e). Each constructor describes a candidate provision.
   Corporate rights must be rights of the indicated capacity in the relevant
   corporation. Mineral rights must accrue by virtue of the indicated instrument. -/
inductive Provision31A where
  | acquireEstate (byState : Fact) (estate : EstateFacts31A)
  | acquireEstateRight (byState : Fact) (estate : EstateFacts31A) (right : EstateRight31A)
  | alterEstateRight (change : RightsChange31A) (estate : EstateFacts31A)
      (right : EstateRight31A)
  | takeOverManagement (byState limitedPeriod publicInterest properPropertyManagement : Fact)
  | amalgamateCorporations (count : Bounds) (publicInterest properManagementOfAny : Fact)
  | alterCorporateRight (change : RightsChange31A) (right : CorporateRight31A)
      (rightInSpecifiedCapacity : Fact)
  | alterMineralRight (change : RightsChange31A) (instrument : MineralInstrument31A)
      (purpose : MineralPurpose31A) (rightAccruesUnderInstrument : Fact)
  | endMineralInstrument (ending : MineralInstrumentEnding31A)
      (instrument : MineralInstrument31A) (purpose : MineralPurpose31A)
  | outsideEnumeratedClasses
  | unclassified
  deriving Repr

def Provision31A.qualifies : Provision31A → Fact
  | .acquireEstate byState estate => byState.both estate.qualifies
  | .acquireEstateRight byState estate right => byState.both (right.qualifies estate)
  | .alterEstateRight _ estate right => right.qualifies estate
  | .takeOverManagement byState limitedPeriod publicInterest properManagement =>
      Fact.all [byState, limitedPeriod, publicInterest.either properManagement]
  | .amalgamateCorporations count publicInterest properManagement =>
      (count.atLeast (.exact 2)).both (publicInterest.either properManagement)
  | .alterCorporateRight _ _ rightInSpecifiedCapacity => rightInSpecifiedCapacity
  | .alterMineralRight _ _ _ rightAccruesUnderInstrument => rightAccruesUnderInstrument
  | .endMineralInstrument _ _ _ => .yes
  | .outsideEnumeratedClasses => .no
  | .unclassified => .evidenceGap

-- Include an unclassified provision if the possible qualifying provisions are incomplete.
def qualifyingLaw31A (provisions : List Provision31A) : Fact :=
  Fact.any (provisions.map Provision31A.qualifies)

structure LawAuthority31A where
  madeByStateLegislature : Fact
  reservedForPresidentialConsideration : Fact
  presidentialAssentOnThatReservation : TimedAction
  deriving Repr

-- The first proviso requires both reservation and assent on that reservation.
def LawAuthority31A.passes (authority : LawAuthority31A) (assessment : Bounds) : Fact :=
  authority.madeByStateLegislature.negate.either
    (authority.reservedForPresidentialConsideration.both
      (authority.presidentialAssentOnThatReservation.byDate assessment))

/- Amendment history from the PDF notes. The First Amendment inserted 31A
   retrospectively. The Fourth retrospectively substituted clause (1) and added
   raiyats and under-raiyats. The Seventeenth inserted the second proviso from
   20 June 1964 and retrospectively substituted the estate definition. Both
   supplied core clauses were in place by that date. Earlier application of
   their reconstructed text requires an input about the effect of those changes.
   The Forty-fourth changed the protected grounds from 20 June 1979. The
   geographic inputs use stable identities through the Madras/Tamil Nadu and
   Kerala/Keralam name changes of 14 January 1969 and 25 August 2026. -/
def secondProvisoStart31A : Nat := 19640620

def groundsChange31A : Nat := 19790620

structure Timing31A where
  assessment : Bounds
  suppliedCoreTextAppliesEarlier : Fact
  deriving Repr

def Timing31A.coreApplies (time : Timing31A) : Fact :=
  (time.assessment.atLeast (.exact secondProvisoStart31A)).either
    time.suppliedCoreTextAppliesEarlier

def RightsGround.covered31A (ground : RightsGround) (assessment : Bounds) : Fact :=
  match ground with
  | .article14 => .yes
  | .article19 => .yes
  | .formerArticle31 => (assessment.atLeast (.exact groundsChange31A)).negate
  | .unverified => .evidenceGap
  | _ => .no

/- Clause (1) gives priority over article 13 for the stated grounds of voidness.
   The result concerns the specified ground. The acquisition prohibition in
   the second proviso is evaluated by acquisitionBar31A. -/
def voidnessBar31A (time : Timing31A) (authority : LawAuthority31A)
    (qualifyingLaw : Fact) (ground : RightsGround) : Fact :=
  Fact.all [
    time.coreApplies,
    authority.passes time.assessment,
    qualifyingLaw,
    ground.covered31A time.assessment
  ]

/- The ceiling comparison concerns the particular portion, measured under the
   applicable law for the holder, with any required allocation already applied.
   A known legal determination can supply coverage directly. Unresolved covers
   cases where the source gives no usable limit or rule for allocating it. -/
inductive CeilingCoverage31A where
  | determined (withinCeiling : Fact)
  | measured (extentInApplicableMeasure applicableCeiling : Bounds)
  | unresolved
  deriving Repr

def CeilingCoverage31A.within : CeilingCoverage31A → Fact
  | .determined withinCeiling => withinCeiling
  | .measured extent ceiling => ceiling.atLeast extent
  | .unresolved => .evidenceGap

inductive AcquisitionObject31A where
  | land
  | buildingOrStructure (standingOnLand appurtenantToLand : Fact)
  | unclassified
  deriving Repr

structure Acquisition31A where
  lawProvidesForAcquisitionOfEstateByState : Fact
  estate : EstateFacts31A
  relevantLandComprisedInEstate : Fact
  personallyCultivatedByHolder : Fact
  ceilingCoverage : CeilingCoverage31A
  object : AcquisitionObject31A
  lawProvidesForPayment : Fact
  compensationRate : Bounds
  marketValueOfObject : Bounds
  deriving Repr

def Acquisition31A.compensationSufficient (taking : Acquisition31A) : Fact :=
  taking.lawProvidesForPayment.both
    (taking.compensationRate.atLeast taking.marketValueOfObject)

/- Two readings of the building/structure reference. On the first, the
   referenced land must be within the ceiling. On the second, the reference is
   to the personally cultivated land in the estate. On either reading the
   connection may be by location or appurtenance. For a building or structure,
   the ceiling input describes the linked land relevant to the first reading. -/
def Acquisition31A.coveredObject (taking : Acquisition31A)
    (structureRequiresWithinCeilingLand : Bool) : Fact :=
  match taking.object with
  | .land => taking.ceilingCoverage.within
  | .buildingOrStructure standing appurtenant =>
      (standing.either appurtenant).both
        (if structureRequiresWithinCeilingLand then taking.ceilingCoverage.within else .yes)
  | .unclassified => .evidenceGap

-- A yes establishes the second proviso's prohibition for the acquisition.
def acquisitionBar31A (assessment : Bounds) (authority : LawAuthority31A)
    (taking : Acquisition31A) : ReadingResult :=
  let common := Fact.all [
    assessment.atLeast (.exact secondProvisoStart31A),
    authority.passes assessment,
    taking.lawProvidesForAcquisitionOfEstateByState,
    taking.estate.qualifies,
    taking.relevantLandComprisedInEstate,
    taking.personallyCultivatedByHolder,
    taking.compensationSufficient.negate
  ]
  compareReadings (common.both (taking.coveredObject true))
    (common.both (taking.coveredObject false))

private def editionDate : Bounds := .exact 20260910

private def nonStateLaw31A : LawAuthority31A :=
  ⟨.no, .evidenceGap, .unverified⟩

private def landTaking31A : Acquisition31A where
  lawProvidesForAcquisitionOfEstateByState := .yes
  estate := ⟨.no, some .other, .no, none, .yes, .yes, .no⟩
  relevantLandComprisedInEstate := .yes
  personallyCultivatedByHolder := .yes
  ceilingCoverage := .measured (.exact 10) (.exact 10)
  object := .land
  lawProvidesForPayment := .yes
  compensationRate := .exact 99
  marketValueOfObject := .exact 100

example :
    (Provision31A.amalgamateCorporations ⟨1, some 2⟩ .yes .no).qualifies =
      .evidenceGap ∧
    (Provision31A.amalgamateCorporations (.exact 2) .no .yes).qualifies = .yes ∧
    (Provision31A.takeOverManagement .yes .no .yes .yes).qualifies = .no := by decide

example :
    voidnessBar31A ⟨editionDate, .evidenceGap⟩ ⟨.yes, .yes, .decisionOpen⟩
      .yes .article14 = .authorityPending ∧
    voidnessBar31A ⟨editionDate, .evidenceGap⟩
      ⟨.yes, .no, .occurred editionDate⟩ .yes .article14 = .no ∧
    voidnessBar31A ⟨⟨19790619, some 19790620⟩, .evidenceGap⟩
      nonStateLaw31A .yes .formerArticle31 = .evidenceGap := by decide

example :
    acquisitionBar31A editionDate nonStateLaw31A landTaking31A = .agreed .yes ∧
    acquisitionBar31A editionDate nonStateLaw31A
      { landTaking31A with compensationRate := .exact 100 } = .agreed .no ∧
    acquisitionBar31A editionDate nonStateLaw31A
      { landTaking31A with compensationRate := ⟨99, some 100⟩ } = .agreed .evidenceGap ∧
    acquisitionBar31A editionDate nonStateLaw31A
      { landTaking31A with ceilingCoverage := .measured (.exact 10) ⟨9, some 10⟩ } =
        .agreed .evidenceGap := by decide

example :
    acquisitionBar31A editionDate nonStateLaw31A
      { landTaking31A with
        object := .buildingOrStructure .no .yes
        ceilingCoverage := .measured (.exact 11) (.exact 10) } = .disputed .no .yes ∧
    acquisitionBar31A (.exact 19640619) nonStateLaw31A landTaking31A =
      .agreed .no := by decide

-- ART 31B | PDF 49 | Ninth Schedule validation and continuation; listing, contrary dispositions, and competent legislative changes are external inputs

/- Amendment history from the PDF note. The First Amendment inserted 31B
   effective 18 June 1951. The operative retrospective language reaches an
   allegation of past voidness once 31B applies at the assessment. Supply the
   listing status at that assessment, including any question about the version
   of a listed Act or Regulation. The supplied pages contain no schedule entries. -/
def start31B : Nat := 19510618

structure Listing31B where
  assessment : Bounds
  actOrRegulationSpecifiedInNinthSchedule : Fact
  deriving Repr

def Listing31B.applies (listing : Listing31B) : Fact :=
  (listing.assessment.atLeast (.exact start31B)).both
    listing.actOrRegulationSpecifiedInNinthSchedule

inductive Subject31B where
  | listedInstrument
  | provision (partOfInstrumentAsSpecified : Fact)
  deriving Repr

def Subject31B.covered : Subject31B → Fact
  | .listedInstrument => .yes
  | .provision partOfInstrumentAsSpecified => partOfInstrumentAsSpecified

def RightsGround.covered31B : RightsGround → Fact
  | .article14 => .yes
  | .article19 => .yes
  | .formerArticle31 => .yes
  | .otherPartIII => .yes
  | .outsidePartIII => .no
  | .unverified => .evidenceGap

inductive VoidnessClaim31B where
  | present
  | allegedPast (date : Bounds)
  deriving Repr

/- 31B operates without prejudice to 31A. A ground about a former right is
   supplied as a Part III claim for the period when the right was conferred.
   Past allegations carry an ordering check against the assessment date. The
   alleged date need not fall after insertion of 31B or after listing. -/
def voidnessBar31B (listing : Listing31B) (subject : Subject31B)
    (claim : VoidnessClaim31B) (ground : RightsGround) : Fact :=
  let relevantTime :=
    match claim with
    | .present => .yes
    | .allegedPast date => listing.assessment.atLeast date
  Fact.all [listing.applies, subject.covered, relevantTime, ground.covered31B]

inductive DispositionKind31B where
  | judgment
  | decree
  | order
  | other
  | unverified
  deriving Repr

inductive DispositionIssuer31B where
  | court
  | tribunal
  | other
  | unverified
  deriving Repr

structure ContraryDisposition31B where
  kind : DispositionKind31B
  issuer : DispositionIssuer31B
  issued : TimedAction
  contraryAsToSubject : Fact
  ground : RightsGround
  deriving Repr

/- The first reading confines the override to dispositions resting on the
   Part III grounds specified in the validation sentence. The second reads
   "any" contrary disposition with the continuation language, regardless of
   its ground. These are textual readings. The result concerns the identified
   disposition's contrary effect, with legislative changes assessed separately. -/
def dispositionOverride31B (listing : Listing31B) (subject : Subject31B)
    (disposition : ContraryDisposition31B) : ReadingResult :=
  let kind :=
    match disposition.kind with
    | .judgment | .decree | .order => Fact.yes
    | .other => Fact.no
    | .unverified => Fact.evidenceGap
  let issuer :=
    match disposition.issuer with
    | .court | .tribunal => Fact.yes
    | .other => Fact.no
    | .unverified => Fact.evidenceGap
  let common := Fact.all [
    listing.applies, subject.covered, kind, issuer,
    disposition.issued.byDate listing.assessment, disposition.contraryAsToSubject
  ]
  compareReadings (common.both disposition.ground.covered31B) common

inductive LegislativeChangeKind31B where
  | repeal
  | amendmentDisplacingQueriedText
  | amendmentRetainingQueriedText
  | unverifiedEffect
  deriving Repr

structure LegislativeChange31B where
  kind : LegislativeChangeKind31B
  madeByCompetentLegislature : Fact
  takesEffect : TimedAction
  effectStillOperativeAtAssessment : Fact
  deriving Repr

def LegislativeChange31B.displaces (change : LegislativeChange31B)
    (assessment : Bounds) : Fact :=
  let effect :=
    match change.kind with
    | .repeal | .amendmentDisplacingQueriedText => Fact.yes
    | .amendmentRetainingQueriedText => Fact.no
    | .unverifiedEffect => Fact.evidenceGap
  Fact.all [
    effect, change.madeByCompetentLegislature, change.takesEffect.byDate assessment,
    change.effectStillOperativeAtAssessment
  ]

/- Continuation concerns the listed instrument as queried, subject to competent
   repeal or amendment. Supply the changes relevant to that version and their
   remaining effect, including the effect of any later restoration. The
   completeness input records whether that legislative evidence is complete. -/
def continuesUnder31B (listing : Listing31B) (changes : List LegislativeChange31B)
    (recordComplete : Fact) : Fact :=
  let unverifiedChange := if recordComplete = .yes then Fact.no else Fact.evidenceGap
  let displaced := (Fact.any (changes.map (·.displaces listing.assessment))).either
    unverifiedChange
  listing.applies.both displaced.negate

private def confirmedListing31B : Listing31B := ⟨editionDate, .yes⟩

private def testDisposition31B : ContraryDisposition31B :=
  ⟨.order, .tribunal, .occurred (.exact 19500101), .yes, .article14⟩

example :
    voidnessBar31B confirmedListing31B (.provision .yes)
      (.allegedPast (.exact 19500101)) .article14 = .yes ∧
    voidnessBar31B confirmedListing31B (.provision .evidenceGap)
      .present .article14 = .evidenceGap ∧
    voidnessBar31B confirmedListing31B .listedInstrument .present .outsidePartIII = .no ∧
    voidnessBar31B ⟨.exact 19510617, .yes⟩ .listedInstrument .present .article14 = .no ∧
    voidnessBar31B ⟨.exact 19510618, .yes⟩ .listedInstrument .present .article14 = .yes := by
  decide

example :
    dispositionOverride31B confirmedListing31B .listedInstrument testDisposition31B =
      .agreed .yes ∧
    dispositionOverride31B confirmedListing31B .listedInstrument
      { testDisposition31B with ground := .outsidePartIII } = .disputed .no .yes := by
  decide

example :
    continuesUnder31B confirmedListing31B
      [⟨.repeal, .yes, .occurred editionDate, .yes⟩] .yes = .no ∧
    continuesUnder31B confirmedListing31B
      [⟨.repeal, .no, .occurred editionDate, .yes⟩] .yes = .yes ∧
    continuesUnder31B confirmedListing31B
      [⟨.amendmentDisplacingQueriedText, .yes,
        .occurred ⟨20260910, some 20260911⟩, .yes⟩] .yes = .evidenceGap ∧
    continuesUnder31B confirmedListing31B [] .evidenceGap = .evidenceGap := by decide

end IndianConstitution.EstateAndScheduleProtections
