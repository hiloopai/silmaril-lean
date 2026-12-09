module

public import Silmaril.Formats.JsonWire.Path.Defs
public import Silmaril.Semantics.SQLite.Relational.Value.Defs

/-! # Absolute singular reads over decoded JSON

The two source ASTs describe selector kinds after tokenization and name decoding.
They lower to one read path over `JsonWire.Ast`. Ordinary key and index steps
reuse `JsonStep` and `JsonWire.Path`. See `README.md` for the RFC 9535 and
SQLite 3.54.1 pins and the input and observation boundaries.
-/

@[expose] public section

namespace Silmaril.Formats.JsonPathProfile

/-- An end-relative distance of one addresses the last element. -/
abbrev EndDistance := {n : Nat // 0 < n}

inductive ReadStep where
  | absolute (step : JsonStep)
  | fromEnd (distance : EndDistance)
  deriving DecidableEq, Repr

abbrev ReadPath := List ReadStep
abbrev Lookup (N : Type) := Except JsonWire.Path.LookupError (Option (JsonWire.Ast N))

def ReadPath.ofAbsolute (path : JsonPath) : ReadPath := path.map ReadStep.absolute

/-- Resolve the distance against the current array. Guard subtraction so a
distance past the beginning gives absence instead of selecting index zero. -/
def resolveStep {N : Type} (root : JsonWire.Ast N) : ReadStep → Lookup N
  | .absolute step => JsonWire.Path.resolveStep root step
  | .fromEnd distance =>
    match root with
    | .list elems =>
      let items := elems.toList
      if distance.val ≤ items.length then .ok items[items.length - distance.val]?
      else .ok none
    | _ => .ok none

/-- A selected JSON null is `.ok (some (.scalar none))`. Absence is `.ok none`.
Lookup errors, such as a duplicate matching key, propagate. -/
def resolve {N : Type} (root : JsonWire.Ast N) : ReadPath → Lookup N
  | [] => .ok (some root)
  | step :: rest =>
    match resolveStep root step with
    | .ok (some child) => resolve child rest
    | .ok none => .ok none
    | .error err => .error err

/-- A fallback is available for an admitted singular read and applies on absence. -/
def resolveD {N : Type} (root : JsonWire.Ast N) (path : ReadPath)
    (fallback : JsonWire.Ast N) : Except JsonWire.Path.LookupError (JsonWire.Ast N) :=
  (resolve root path).map (·.getD fallback)

namespace Rfc9535

/-- The name payload is the decoded member name. Dot shorthand and either
quoted spelling reach the same constructor. Slice and filter stand for
unsupported selector kinds without retaining their payloads. -/
inductive Selector where
  | name (member : String)
  | index (i : Int)
  | wildcard | slice | filter
  deriving DecidableEq, Repr

inductive Segment where
  | child (selectors : List Selector)
  | descendant (selectors : List Selector)
  deriving DecidableEq, Repr

/-- A query beginning at `$`. A query can represent a selector with many results. -/
abbrev Query := List Segment

inductive AdmissionError where
  | emptyChild
  | nonSingular (segment : Segment)
  | indexOutOfRange (i : Int)
  deriving DecidableEq, Repr

/-- RFC 9535 §2.1 and §2.3.3.1, using the exact I-JSON integer interval. -/
def maxIndex : Nat := 9007199254740991

def lowerIndex (i : Int) : Except AdmissionError ReadStep :=
  if i.natAbs ≤ maxIndex then
    match i with
    | .ofNat n => .ok (.absolute (.index n))
    | .negSucc n => .ok (.fromEnd ⟨n + 1, Nat.zero_lt_succ n⟩)
  else .error (.indexOutOfRange i)

def lowerSegment : Segment → Except AdmissionError ReadStep
  | .child [.name member] => .ok (.absolute (.key member))
  | .child [.index i] => lowerIndex i
  | .child [] => .error .emptyChild
  | segment => .error (.nonSingular segment)

/-- Admit a query when every segment is a singleton name or index child. -/
def lower (query : Query) : Except AdmissionError ReadPath := query.mapM lowerSegment

/-- Use one child selector per read step. The index range is checked by `lower`. -/
def ofReadStep : ReadStep → Segment
  | .absolute (.key name) => .child [.name name]
  | .absolute (.index i) => .child [.index (.ofNat i)]
  | .fromEnd d => .child [.index (.negSucc (d.val - 1))]

def ofReadPath (path : ReadPath) : Query := path.map ofReadStep

end Rfc9535

namespace SQLite

open Silmaril.SQLite.Relational (SqlValue Text)

/-- Steps after `$` in SQLite's full path argument. For a quoted label, the
payload is its decoded name. The bare `[#]` position is represented separately. -/
inductive Step where
  | bareLabel (name : String)
  | quotedLabel (name : String)
  | index (i : Nat)
  | fromEnd (distance : Nat)
  | append
  deriving DecidableEq, Repr

abbrev Path := List Step

inductive AdmissionError where
  | invalidBareLabel (name : String)
  | nulInLabel (name : String)
  | zeroFromEnd
  | appendPosition
  deriving DecidableEq, Repr

/-- A bare label must fit in one dot segment. NUL is checked by `lowerLabel`. -/
def validBareLabel (name : String) : Bool :=
  match name.toList with
  | [] => false
  | c :: _ => c != '"' && !(name.contains '.') && !(name.contains '[')

def lowerLabel (name : String) : Except AdmissionError ReadStep :=
  if name.contains '\x00' then .error (.nulInLabel name) else .ok (.absolute (.key name))

def lowerStep : Step → Except AdmissionError ReadStep
  | .bareLabel name =>
    if validBareLabel name then lowerLabel name else .error (.invalidBareLabel name)
  | .quotedLabel name => lowerLabel name
  | .index i => .ok (.absolute (.index i))
  | .fromEnd 0 => .error .zeroFromEnd
  | .fromEnd (n + 1) => .ok (.fromEnd ⟨n + 1, Nat.zero_lt_succ n⟩)
  | .append => .error .appendPosition

/-- Admit a one-path read. SQLite accepts `[#]` and `[#-0]` and finds no
element there on a read. This profile diagnoses both before lookup. -/
def lowerRead (path : Path) : Except AdmissionError ReadPath := path.mapM lowerStep

/-- Choose a quoted spelling for every decoded key. -/
def ofReadStep : ReadStep → Step
  | .absolute (.key name) => .quotedLabel name
  | .absolute (.index i) => .index i
  | .fromEnd d => .fromEnd d.val

def ofReadPath (path : ReadPath) : Path := path.map ofReadStep

inductive ProjectionError where
  | nonScalarUnicode
  | number
  | container
  deriving DecidableEq, Repr

/-- SQL storage values for a single `json_extract` path within this projection
profile. The decoded AST forgets token spelling needed for number classification
and for SQLite's container text; those cases report an unsupported projection. -/
def project {N : Type} : Option (JsonWire.Ast N) → Except ProjectionError SqlValue
  | none | some (.scalar none) => .ok .null
  | some (.scalar (some (.bool b))) => .ok (.integer (if b then 1 else 0))
  | some (.scalar (some (.string units))) =>
    match JsonWire.unitsString? units with
    | some s => .ok (.text (Text.utf8 s))
    | none => .error .nonScalarUnicode
  | some (.scalar (some (.number _))) => .error .number
  | some (.list _) | some (.map _) => .error .container

end SQLite

/-- Bounds on the decoded steps representable in both read profiles. -/
def ReadStep.IsShared : ReadStep → Prop
  | .absolute (.key name) => name.contains '\x00' = false
  | .absolute (.index i) => i ≤ Rfc9535.maxIndex
  | .fromEnd distance => distance.val ≤ Rfc9535.maxIndex

def ReadPath.IsShared (path : ReadPath) : Prop := ∀ step ∈ path, ReadStep.IsShared step

end Silmaril.Formats.JsonPathProfile
