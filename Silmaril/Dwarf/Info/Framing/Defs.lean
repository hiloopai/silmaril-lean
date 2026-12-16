module

public import Silmaril.Dwarf.Info.Traversal.Defs

/-! # Restartable DWARF 4/5 unit framing (§7.5) -/

@[expose] public section
namespace Silmaril.Dwarf.Info.Framing

open Wire (Cursor Endian)
open Traversal (Table Record)

/-- No attribute values or semantic claims. A header has no code.
Code zero denotes a null entry and cannot name a DIE. -/
structure Mark where
  owner : UnitId
  extent : Tables.Extent
  code : Option Nat
  deriving DecidableEq, Repr

def project (r : Record) : Mark :=
  match r with
  | .header h => ⟨h.id, r.extent, none⟩
  | .event id (.entry d) => ⟨id, r.extent, some d.code⟩
  | .event id (.close ..) => ⟨id, r.extent, some 0⟩

def atStart (marks : List Mark) (i : Nat) : Option Mark :=
  marks.find? (·.extent.start == i)

/-- Original bytes and complete abbreviation tables, shared across restarts. -/
structure Session where
  endian : Endian
  objectId : Nat
  space : Space
  data : ByteArray
  tables : List Table
  deriving DecidableEq

/-- Try the released profile first. The fallback permits opaque user
attribute names under the same standard form and table framing rules. -/
def start (p : Profile) (e : Endian) (sections : Sections) (obj : Nat) (s : Space) :
    Except Error Session :=
  match sections .abbrev, sections s.sectionId with
  | some abbr, some data =>
    match Traversal.scan p abbr with
    | .ok ts => .ok ⟨e, obj, s, data, ts⟩
    | .error _ => (Traversal.scanWith true p abbr).map fun ts => ⟨e, obj, s, data, ts⟩
  | _, _ => .error (.wire .missingSection)

/-- Depth zero expects the root. Positive depth counts open child lists. -/
structure Active where
  header : Header
  table : Table
  depth : Nat
  deriving DecidableEq, Repr

/-- Raw state for finite certificates. It has no provenance by itself. -/
structure State where
  pos : Nat
  active : Option Active
  deriving DecidableEq, Repr

def initial : State := ⟨0, none⟩

def Session.finished (s : Session) (st : State) : Bool :=
  st.pos == s.data.size && st.active.isNone

def Session.cursor (s : Session) (pos limit : Nat) : Except Error Cursor :=
  if h : pos ≤ limit ∧ limit ≤ s.data.size then .ok ⟨s.data, pos, limit, h⟩
  else .error (.wire .badOffset)

/-- A unit with no remaining child lists ends exactly at its declared limit. -/
def after (h : Header) (t : Table) (depth pos : Nat) : State :=
  ⟨pos, if depth = 0 then none else some ⟨h, t, depth⟩⟩

def transition (a : Active) (ev : Event) : Except Error (Mark × State) :=
  let h := a.header
  match ev with
  | .close _ stop =>
    if a.depth = 0 then .error (.invalid "null root")
    else finish h (a.depth - 1) stop
  | .entry d =>
    let h := if a.depth = 0 then h.infer d.tag else h
    let ok := if a.depth = 0 then d.tag == h.kind.rootTag
      else decide (d.tag ∉ [0x11, 0x3c, 0x41, 0x4a])
    if ok && knownTag h.version d.tag then
      finish h (if d.children then a.depth + 1 else a.depth) d.stop
    else .error (.invalid "entry tag")
where
  finish (h : Header) (depth stop : Nat) : Except Error (Mark × State) :=
    if (depth == 0) == (stop == h.stop) then
      .ok (project (.event h.id ev), after h a.table depth stop)
    else .error (.invalid "unbalanced unit")

/-- Read at most one header or one DIE, discarding the DIE after projection.
The cursor limit never crosses the active contribution. -/
def Session.read (s : Session) (st : State) : Except Error (Mark × State) :=
  match st.active with
  | none => do
    let c ← s.cursor st.pos s.data.size
    let ((fmt, body), _) ← Read.field (Wire.contribution s.endian) c
    let (h, first) ← Read.header s.endian fmt ⟨s.objectId, s.space, st.pos⟩ body
    unless h.Encoded s.endian s.data && first.pos == h.first && h.first < h.stop do
      throw (.invalid "unit header")
    let some t := s.tables.find? (·.extent.start == h.abbrevOffset)
      | throw (.missing "abbreviation table start")
    return (project (.header h), ⟨h.first, some ⟨h, t, 0⟩⟩)
  | some a => do
    let c ← s.cursor st.pos a.header.stop
    let (ev, _) ← Read.event s.endian a.header a.table.declarations none c
    transition a ev

def Session.step (s : Session) (st : State) : Except Error (Mark × State) :=
  match s.read st with
  | .error err => .error err
  | .ok (m, next) =>
    if m.extent.start = st.pos ∧ st.pos < next.pos ∧ m.extent.stop = next.pos ∧
        next.pos ≤ s.data.size then .ok (m, next)
    else .error (.invalid "record extent")

/-- Advance by at most `count` records. Stop as soon as the record
containing `goal` has been read, or at the end of the section. -/
def Session.chunk (s : Session) (st : State) (count goal : Nat) : Except Error (List Mark × State) :=
  go st [] count
where
  go (cur : State) (acc : List Mark) : Nat → Except Error (List Mark × State)
    | 0 => .ok (acc.reverse, cur)
    | n + 1 =>
      if s.finished cur || goal < cur.pos then .ok (acc.reverse, cur)
      else match s.step cur with
        | .error err => .error err
        | .ok (m, next) => go next (m :: acc) n

/-- The whole scan. Chunked callers can discard earlier marks. -/
def Session.scan (s : Session) : Except Error (List Mark × State) :=
  s.chunk initial (s.data.size + 1) s.data.size

/-- A prefix consists entirely of successful single-record steps. -/
inductive Path (s : Session) : State → List Mark → State → Prop where
  | nil (st) : Path s st [] st
  | cons {st m mid ms last} : s.step st = .ok (m, mid) → Path s mid ms last →
      Path s st (m :: ms) last

/-- Separate finite chunk checks compose without replaying earlier records.
Certificates are indexed by the same immutable session. -/
inductive Reached (s : Session) : State → Prop where
  | zero : Reached s initial
  | next {st n goal ms last} : Reached s st → s.chunk st n goal = .ok (ms, last) → Reached s last

structure Checkpoint (s : Session) where
  state : State
  checked : Reached s state

def Session.begin (s : Session) : Checkpoint s := ⟨initial, .zero⟩

/-- Use the returned checkpoint in the next call. The erased certificate
requires no list of past marks at runtime. -/
def Checkpoint.advance {s : Session} (cp : Checkpoint s) (count goal : Nat) :
    Except Error (List Mark × Checkpoint s) :=
  match ok : s.chunk cp.state count goal with
  | .error err => .error err
  | .ok (ms, last) => .ok (ms, ⟨last, .next cp.checked ok⟩)

/-- Exhausting a budget is different from proving absence. -/
inductive Result where
  | pending
  | answer (mark : Option Mark)
  deriving DecidableEq, Repr

/-- Reuse the returned checkpoint on pending. A backwards query would
require earlier marks or a saved earlier checkpoint. -/
def Checkpoint.probe {s : Session} (cp : Checkpoint s) (count goal : Nat) :
    Except Error (Result × Checkpoint s) :=
  if goal < cp.state.pos then .error (.invalid "goal precedes checkpoint")
  else match cp.advance count goal with
    | .error err => .error err
    | .ok (ms, next) =>
      if goal < next.state.pos || s.finished next.state then
        .ok (.answer (atStart ms goal), next)
      else .ok (.pending, next)

/-- An answer justified by a prefix alone. No premise about the unread
suffix and no arbitrary starting offset or candidate list. -/
def Answered (s : Session) (goal : Nat) (result : Option Mark) : Prop :=
  ∃ ms last, Path s initial ms last ∧ (goal < last.pos ∨ s.finished last) ∧ atStart ms goal = result

/-- Independent bytes underlying each emitted mark. The transition
checks nesting depth, root kind and the unit end. It interprets no
attribute values and can carry an open unit into the next chunk. -/
inductive Frames (s : Session) : State → List Mark → State → Prop where
  | nil (st) : Frames s st [] st
  | header {pos h t ms last} :
      h.id = ⟨s.objectId, s.space, pos⟩ → h.Encoded s.endian s.data → h.first < h.stop →
      t ∈ s.tables → t.extent.start = h.abbrevOffset →
      Frames s ⟨h.first, some ⟨h, t, 0⟩⟩ ms last →
      Frames s ⟨pos, none⟩ (project (.header h) :: ms) last
  | event {pos a c ev rest m mid ms last} :
      c.data = s.data → c.pos = pos → c.limit = a.header.stop →
      Payload.EventBytes s.endian a.header a.table.declarations c ev rest →
      transition a ev = .ok (m, mid) → Frames s mid ms last →
      Frames s ⟨pos, some a⟩ (m :: ms) last

end Silmaril.Dwarf.Info.Framing
