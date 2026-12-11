module

public import Silmaril.Formats.Sqlite.File.Header.Defs
public import Silmaril.Formats.Sqlite.Locking.Defs

/-! # Detached SQLite rollback journals

`Raw` retains every byte. Its local reads require complete fields but do
not require an active header. `Layout` and `Conforms` specify a strict
complete wire profile. Neither predicates hotness or drives playback.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.RollbackJournal

def magic : List UInt8 := [0xd9, 0xd5, 0x05, 0xf9, 0x20, 0xa1, 0x63, 0xd7]

/-- SQLite's pager_cksum. Each record starts afresh at the segment nonce.
Unsigned page bytes at P-200, P-400, ... above zero are added modulo 2^32. -/
def checksum (nonce : UInt32) (page : File.View) : UInt32 := Id.run do
  let mut sum := nonce
  for i in [1:(page.length - 1) / 200 + 1] do
    sum := sum + ((page.get? (page.length - 200 * i)).getD 0).toUInt32
  return sum

structure Raw where
  source : ByteArray

structure Header where
  signature : List UInt8
  count : Nat
  nonce : UInt32
  originalSize : Nat
  sector : Nat
  pageSize : Nat
  deriving DecidableEq, Repr

def Raw.header? (r : Raw) (off : Nat) : Option Header := do
  let v ← (File.View.ofByteArray r.source).sub? off 28
  let sig ← v.sub? 0 8
  return ⟨sig.materialize.data.toList, ← v.be? 8 4, (← v.be? 12 4).toUInt32,
    ← v.be? 16 4, ← v.be? 20 4, ← v.be? 24 4⟩

def toEnd : Nat := 0xffffffff

def Header.recordSize (h : Header) : Nat := h.pageSize + 8

/-- The sentinel counts complete physical records. Zero is literal. -/
def Header.recordCount (h : Header) (remaining : Nat) : Nat :=
  if h.count = toEnd then remaining / h.recordSize else h.count

def validSector (n : Nat) : Bool :=
  [32,64,128,256].contains n || File.validPageSize n

structure Record where
  number : Nat
  page : File.View
  stored : UInt32

def Raw.record? (r : Raw) (pageSize off : Nat) : Option Record := do
  let v := File.View.ofByteArray r.source
  let number ← v.be? off 4
  let page ← v.sub? (off + 4) pageSize
  let sum ← v.be? (off + 4 + pageSize) 4
  return ⟨number, page, sum.toUInt32⟩

structure Segment where
  offset : Nat
  header : Header
  records : List Record

def Segment.dataEnd (s : Segment) : Nat :=
  s.offset + s.header.sector + s.records.length * s.header.recordSize

/-- SQLite's journalHdrOffset, for a positive sector size. -/
def Segment.next (s : Segment) : Nat :=
  ((s.dataEnd - 1) / s.header.sector + 1) * s.header.sector

/-- Bound both the sector and the complete record array before enumeration. -/
def Raw.segment? (r : Raw) (stop off : Nat) : Option Segment := do
  let h ← r.header? off
  let start := off + h.sector
  let n := h.recordCount (r.source.size - start)
  guard (28 ≤ h.sector ∧ start + n * h.recordSize ≤ stop ∧ stop ≤ r.source.size)
  let records ← (List.range n).mapM fun i => r.record? h.pageSize (start + i * h.recordSize)
  return ⟨off, h, records⟩

/-- Footer in a child journal. Retain the name as bytes, never a host path. -/
structure Super where
  offset : Nat
  marker : Nat
  name : List UInt8
  stored : UInt32
  deriving DecidableEq, Repr

def Raw.footerMagic (r : Raw) : Bool :=
  (r.source.extract (r.source.size - 8) r.source.size).toList == magic

def Raw.super? (r : Raw) : Option Super := do
  guard r.footerMagic
  let v := File.View.ofByteArray r.source
  let n ← v.be? (r.source.size - 16) 4
  guard (n + 20 ≤ r.source.size)
  let start := r.source.size - (n + 20)
  let name ← v.sub? (start + 4) n
  return ⟨start, ← v.be? start 4, name.materialize.data.toList,
    (← v.be? (r.source.size - 12) 4).toUInt32⟩

/-- Unlike the page checksum, SQLite specifies signed bytes for this sum. -/
def nameSum (name : List UInt8) : UInt32 :=
  name.foldl (fun s b => s + (if b < 128 then b.toUInt32 else b.toUInt32 - 256)) 0

/-- Default SQLite 3.54.1 spelling, without SQLITE_ENABLE_8_3_NAMES. -/
def validName (name : List UInt8) : Bool :=
  let suffix := name.drop (name.length - 12)
  suffix.length == 12 && !name.contains 0 && suffix.take 3 == [45,109,106] &&
    suffix[9]? == some 57 && (suffix.drop 3).all fun c =>
      (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 70) || (97 ≤ c && c ≤ 102)

structure Journal where
  segments : List Segment
  super : Option Super

def Journal.records (j : Journal) : List Record := j.segments.flatMap (·.records)

def Journal.page? (j : Journal) (p : Nat) : Option File.View :=
  (j.records.find? (·.number == p)).map (·.page)

def Journal.originalSize? (j : Journal) : Option Nat :=
  j.segments.head?.map (·.header.originalSize)

def Journal.stop (j : Journal) (b : ByteArray) : Nat :=
  (j.super.map (·.offset)).getD b.size

/-- Only a child-journal trailer may start after a final alignment gap. -/
def Segment.finalAt (s : Segment) (stop size : Nat) : Bool :=
  s.dataEnd == stop || (stop < size && s.next == stop)

/-- Nonempty sequence of consecutive physical segments, in file order. -/
inductive Layout (r : Raw) (stop : Nat) : Nat → List Segment → Prop where
  | last {off : Nat} {s : Segment} (read : r.segment? stop off = some s) (done : s.finalAt stop r.source.size) :
      Layout r stop off [s]
  | more {off : Nat} {s : Segment} {ss : List Segment} (read : r.segment? stop off = some s) (cont : s.finalAt stop r.source.size = false)
      (step : off < s.next ∧ s.next < stop) (rest : Layout r stop s.next ss) :
      Layout r stop off (s :: ss)

def Raw.segments? (r : Raw) (stop off : Nat) : Option (List Segment) :=
  match r.segment? stop off with
  | none => none
  | some s =>
    if s.finalAt stop r.source.size then some [s]
    else if off < s.next ∧ s.next < stop then
      (r.segments? stop s.next).map (s :: ·)
    else none
termination_by stop - off

def zeroGap (b : ByteArray) (start stop : Nat) : Bool :=
  (b.extract start stop).toList.all (· == 0)

def Record.Conforms (rec : Record) (h : Header) : Prop :=
  0 < rec.number ∧ rec.number ≤ h.originalSize ∧ rec.number ≠ Locking.lockBytePage h.pageSize ∧
    rec.page.length = h.pageSize ∧ rec.stored = checksum h.nonce rec.page

instance (rec : Record) (h : Header) : Decidable (rec.Conforms h) := by
  unfold Record.Conforms; infer_instance

def Segment.Conforms (s : Segment) (b : ByteArray) (stop : Nat) (first : Header) : Prop :=
  s.header.signature = magic ∧ s.header.sector = first.sector ∧
    s.header.pageSize = first.pageSize ∧ s.header.originalSize = first.originalSize ∧
    (s.header.count = toEnd → s.offset = 0 ∧ s.dataEnd = b.size) ∧
    zeroGap b (s.offset + 28) (s.offset + s.header.sector) ∧
    zeroGap b s.dataEnd (min s.next stop) ∧ ∀ rec ∈ s.records, rec.Conforms s.header

instance (s : Segment) (b : ByteArray) (stop : Nat) (h : Header) :
    Decidable (s.Conforms b stop h) := by
  unfold Segment.Conforms; infer_instance

def Journal.Conforms (j : Journal) (b : ByteArray) : Prop :=
  match j.segments with
  | [] => False
  | s :: _ =>
    File.validPageSize s.header.pageSize ∧ validSector s.header.sector ∧
      s.header.originalSize < 0xffffffff ∧
      (∀ t ∈ j.segments, t.Conforms b (j.stop b) s.header) ∧
      (j.records.map (·.number)).Nodup ∧
      (match j.super with
       | none => (Raw.mk b).footerMagic = false
       | some ptr => ptr.marker = Locking.lockBytePage s.header.pageSize ∧
           validName ptr.name ∧ ptr.stored = nameSum ptr.name)

instance (j : Journal) (b : ByteArray) : Decidable (j.Conforms b) := by
  unfold Journal.Conforms
  split <;> first | infer_instance | (split <;> infer_instance)

def Valid (b : ByteArray) (j : Journal) : Prop :=
  (Raw.mk b).super? = j.super ∧ Layout ⟨b⟩ (j.stop b) 0 j.segments ∧ j.Conforms b

def recognize? (maxBytes : Nat) (b : ByteArray) : Option Journal :=
  if b.size > maxBytes then none else
  let r := Raw.mk b
  let ptr := r.super?
  let stop := (ptr.map (·.offset)).getD b.size
  ((r.segments? stop 0).map (fun ss => Journal.mk ss ptr)).filter fun j => decide (j.Conforms b)

structure Checked extends Raw where
  journal : Journal
  valid : Valid source journal

end Silmaril.Formats.Sqlite.RollbackJournal
