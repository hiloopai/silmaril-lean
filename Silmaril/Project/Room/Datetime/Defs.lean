module

public import Silmaril.Logic.Datetime.Defs
public import Silmaril.Numeric.TimeZone.Named.Iana2025b.Defs
import Silmaril.Numeric.TimeZone.Thms

/-! # Datetime rooms over nominal time zone rules -/

@[expose] public section

namespace Silmaril.Project.Room.Datetime

open Silmaril.Logic.Datetime Silmaril.Numeric.TimeZone

/-- Forward readings use the rule's nominal Unix and wall nanosecond coordinates. A fixed
    offset gives the full inverse on the entire Unix coordinate. A schedule certifies
    forward coverage and inverse candidates within its declared horizon. -/
def rulesSemantics (rules : Rules) : ZoneSemantics UnixTime WallTime where
  instantCovered := {instant | rules.Supports instant}
  localAt := rules.toLocal?
  localComplete := match rules with
    | .fixed _ => Set.univ
    | .scheduled _ => ∅
  covered_of_localAt := by
    intro instant wall h
    exact (Rules.toLocal_isSome_iff (rules := rules) (time := instant)).mp (h.symm ▸ rfl)

/-- A signature with zone operations and one named key, matched by literal spelling. -/
def singleZoneSignature (name : String) : Signature := ⟨true, {name}⟩

/-- Interpret the installed key using the supplied rules. Built-in references keep their
    UTC and explicit fixed-offset interpretations. -/
def singleZoneModel (name : String) (rules : Rules) :
    Model (singleZoneSignature name) UnixTime WallTime Offset :=
  ⟨fun _ zone => rulesSemantics (match zone with
    | .utc => .fixed (Offset.ofSeconds 0)
    | .fixed offset => .fixed offset
    | .named _ => rules)⟩

def newYorkSignature : Signature := singleZoneSignature Iana2025b.newYork2025.name

def newYorkRef : ZoneRef newYorkSignature Offset :=
  .named ⟨Iana2025b.newYork2025.name, rfl⟩

def newYorkRoom : Silmaril.Logic.Institution.Room := room UnixTime WallTime Offset newYorkSignature

/-- A simplified interpretation that holds the offset before the autumn transition fixed. -/
def fixedOffsetModel : Model newYorkSignature UnixTime WallTime Offset :=
  singleZoneModel Iana2025b.newYork2025.name (.fixed (Offset.ofSeconds (-14400)))

/-- The bounded named-zone interpretation supplied by IANA 2025b's 2025 rows. -/
def newYorkModel : Model newYorkSignature UnixTime WallTime Offset :=
  singleZoneModel Iana2025b.newYork2025.name Iana2025b.newYork2025.rules

/-- 2025-11-02 01:30:00 on the local coordinate. -/
def foldWall : WallTime := ⟨1762047000000000000⟩

/-- 2025-11-02 05:30:00 on the nominal UTC coordinate. -/
def firstInstant : UnixTime := ⟨1762061400000000000⟩

/-- 2025-11-02 06:30:00 on the nominal UTC coordinate. -/
def secondInstant : UnixTime := ⟨1762065000000000000⟩

/-- At 01:30 there is exactly one observed preimage, 05:30 nominal UTC. -/
def uniqueAtFold : newYorkRoom.Sen :=
  .atom ⟨rfl, newYorkRef, .mustResolve foldWall {firstInstant}⟩

/-- The start of a local civil day indexed from 1970-01-01. -/
def localMidnight (day : Int) : WallTime := ⟨day * nanosecondsPerDay⟩

/-- Both listed instants are observed preimages of the successive local midnights. -/
def midnightPair {S : Signature} (enabled : S.ZoneEnabled) (zone : ZoneRef S Offset)
    (day : Int) (first next : UnixTime) : Sentence S UnixTime WallTime Offset :=
  .conj (.atom ⟨enabled, zone, .mayResolve (localMidnight day) first⟩)
    (.atom ⟨enabled, zone, .mayResolve (localMidnight (day + 1)) next⟩)

/-- Every observed candidate pair for the selected midnights is 86,400 nominal seconds apart.
    The family forbids pairs with any other spacing. Representability is a separate observation. -/
def midnightSpacing {S : Signature} (enabled : S.ZoneEnabled) (zone : ZoneRef S Offset)
    (day : Int) : Set (Sentence S UnixTime WallTime Offset) :=
  {sentence | ∃ first next : UnixTime, next.ticks - first.ticks ≠ nanosecondsPerDay ∧
    sentence = .neg (midnightPair enabled zone day first next)}

/-- The local epoch day for 2025-03-09, the start of the spring transition day. -/
def springDay : Int := 20156

/-- 2025-03-09 05:00:00 on the nominal UTC coordinate. -/
def springFirstInstant : UnixTime := ⟨1741496400000000000⟩

/-- 2025-03-10 04:00:00 on the nominal UTC coordinate. -/
def springNextInstant : UnixTime := ⟨1741579200000000000⟩

end Silmaril.Project.Room.Datetime
