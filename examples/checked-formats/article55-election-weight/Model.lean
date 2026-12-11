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

end Art54

-- ART 55 | PDF 57–58 | Representation, census, vote weights and ballot, subject to census and election evidence
namespace Art55

open Art54 (Jurisdiction)

-- Clause (1) qualifies uniformity by practicability. Assessments of actual
-- uniformity and any practicable improvement are supplied by the caller.
def uniformityDuty (uniformityAchieved furtherUniformityPracticable : Finding) :
    Finding :=
  Finding.either uniformityAchieved (Finding.negate furtherUniformityPracticable)

-- Explanation. Use the census selected for the election cutoff under the
-- supplied version of the text. Publication refers to the relevant figures.
inductive Publication where
  | publishedAt (time : Instant)
  | unpublishedThrough (time : Instant)
  | unknown
  deriving Repr

structure Census where
  taken : Instant
  relevantPublication : Publication
  populations : List (Jurisdiction × Nat)
  deriving Repr

structure CensusHistory where
  censuses : List Census
  completeForPrecedingCensuses : Finding
  deriving Repr

inductive Issue where
  | censusHistoryUnresolved
  | censusOrderUnresolved
  | publicationUnresolved
  | noPublishedPrecedingCensus
  | census1971Unresolved
  deriving DecidableEq, Repr

def publicationBy (cutoff : Instant) (census : Census) : Finding :=
  match census.relevantPublication with
  | .publishedAt time =>
      if time.before census.taken then .unknown
      else if cutoff.before time then .no else .yes
  | .unpublishedThrough time =>
      if time.before cutoff then .unknown else .no
  | .unknown => .unknown

private def census1971 (preceding : List Census) : Except Issue Census :=
  match preceding.filter (fun census => census.taken.year == 1971) with
  | [census] => .ok census
  | _ => .error .census1971Unresolved

private def lastPublished (cutoff : Instant) (preceding : List Census) :
    Except Issue Census :=
  let published := preceding.filter (fun census => publicationBy cutoff census == .yes)
  let latest := published.filter (fun candidate =>
    published.all (fun other => !(candidate.taken.before other.taken)))
  match latest with
  | [candidate] =>
      if preceding.any (fun other =>
          publicationBy cutoff other == .unknown &&
            !(other.taken.before candidate.taken)) then
        .error .publicationUnresolved
      else
        .ok candidate
  | [] =>
      if preceding.any (fun census => publicationBy cutoff census == .unknown) then
        .error .publicationUnresolved
      else
        .error .noPublishedPrecedingCensus
  | _ => .error .censusOrderUnresolved

-- Census order is order of taking, with the election cutoff exclusive for
-- preceding censuses. Publication at the cutoff counts as published.
-- The proviso turns on the first census taken after 2026 and publication of
-- its relevant figures. Once that trigger is met, the ordinary rule resumes.
def applicableCensus (cutoff : Instant) (history : CensusHistory) :
    Except Issue Census :=
  if history.completeForPrecedingCensuses != .yes then
    .error .censusHistoryUnresolved
  else
    let preceding := history.censuses.filter (fun census => census.taken.before cutoff)
    let after2026 := preceding.filter (fun census => census.taken.year > 2026)
    let earliest := after2026.filter (fun candidate =>
      after2026.all (fun other => !(other.taken.before candidate.taken)))
    match earliest with
    | [] => census1971 preceding
    | [first] =>
        match publicationBy cutoff first with
        | .yes => lastPublished cutoff preceding
        | .no => census1971 preceding
        | .unknown => .error .publicationUnresolved
    | _ => .error .censusOrderUnresolved

-- Clauses (2)(a) and (b). Flooring the initial quotient preserves both the
-- count of complete thousands and the comparison of the remainder with 500.
def assemblyMemberVotes (population electedMembers : Nat) : Option Nat :=
  if electedMembers = 0 then none
  else
    let quotient := population / electedMembers
    some (quotient / 1000 + if quotient % 1000 ≥ 500 then 1 else 0)

-- Clause (2)(c). Exactly one-half is discarded. Compare twice the remainder
-- against the denominator to implement the strict threshold with integers.
def parliamentMemberVotes (assemblyVotes electedMembers : Nat) : Option Nat :=
  if electedMembers = 0 then none
  else
    some (assemblyVotes / electedMembers +
      if 2 * (assemblyVotes % electedMembers) > electedMembers then 1 else 0)

-- Clause (3) requires both the specified electoral system and secrecy in the
-- actual vote. The caller supplies findings about how voting was conducted.
-- Quotas, transfer arithmetic, ballot validity and tie rules are unspecified
-- in the supplied text.
inductive VotingSystem where
  | proportionalRepresentationBySingleTransferableVote
  | other
  | unknown
  deriving DecidableEq, Repr

def procedureConforms (systemUsed : VotingSystem) (secretBallot : Finding) : Finding :=
  let conforms :=
    match systemUsed with
    | .proportionalRepresentationBySingleTransferableVote => Finding.yes
    | .other => Finding.no
    | .unknown => Finding.unknown
  Finding.both conforms secretBallot

-- Editorial history. The Forty-second Amendment substituted the Explanation
-- effective 3 January 1977. The Eighty-fourth Amendment substituted 2026 for
-- 2000 effective 21 February 2002. The model uses the supplied amended rule.

theorem «example» :
    assemblyMemberVotes 2999 2 = some 1 ∧
    assemblyMemberVotes 3000 2 = some 2 ∧
    assemblyMemberVotes 499 1 = some 0 ∧
    assemblyMemberVotes 500 1 = some 1 ∧
    assemblyMemberVotes 500 0 = none ∧
    parliamentMemberVotes 9 2 = some 4 ∧
    parliamentMemberVotes 14 3 = some 5 ∧
    parliamentMemberVotes 10 3 = some 3 ∧
    parliamentMemberVotes 10 0 = none ∧
    uniformityDuty .no .yes = .no ∧
    uniformityDuty .no .no = .yes ∧
    procedureConforms .proportionalRepresentationBySingleTransferableVote .no = .no ∧
    procedureConforms .other .yes = .no ∧
    procedureConforms .unknown .yes = .unknown := by decide

-- Synthetic dates and figures for executable boundary tests.
private def sample1971 : Census :=
  ⟨⟨19710301, 0⟩, .publishedAt ⟨19720101, 0⟩, [(.delhi, 3500)]⟩

private def sampleFirstAfter2026 : Census :=
  ⟨⟨20270301, 0⟩, .publishedAt ⟨20300101, 1⟩, []⟩

private def sampleLaterCensus : Census :=
  ⟨⟨20280301, 0⟩, .publishedAt ⟨20290101, 0⟩, []⟩

private def sampleHistory : CensusHistory :=
  ⟨[sampleLaterCensus, sample1971, sampleFirstAfter2026], .yes⟩

private def selectedYear (cutoff : Instant) (history : CensusHistory) : Option Nat :=
  match applicableCensus cutoff history with
  | .ok census => some census.taken.year
  | .error _ => none

theorem censusPublicationBoundary :
    selectedYear ⟨20300101, 0⟩ sampleHistory = some 1971 ∧
    selectedYear ⟨20300101, 1⟩ sampleHistory = some 2028 ∧
    selectedYear ⟨20300101, 1⟩
      ⟨[sample1971, { sampleFirstAfter2026 with relevantPublication := .unknown }], .yes⟩ =
      none := by decide

end Art55

end IndianConstitution.PresidencyA
