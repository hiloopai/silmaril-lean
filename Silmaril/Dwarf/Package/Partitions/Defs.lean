module

public import Silmaril.Dwarf.Package.Index.Defs

/-! # Package-wide extents and contribution-relative offsets -/

@[expose] public section
namespace Silmaril.Dwarf.Package
open Wire

abbrev Sections := Section → Option ByteArray

def Entry.stop (x : Entry) : Nat := x.start.value + x.size

def Entry.Contains (x : Entry) (pos : Nat) : Prop := x.start.value ≤ pos ∧ pos < x.stop
  deriving Decidable

def Entry.Backed (x : Entry) (sections : Sections) : Prop :=
  0 < x.size ∧ ∃ bs ∈ (sections x.start.sectionId).toList, x.stop ≤ bs.size
  deriving Decidable

/-- Exact sharing of auxiliary contributions is allowed. Information units
must be disjoint, and partial overlap of any two cells is rejected. -/
def Entry.Compatible (x y : Entry) : Prop :=
  x.start.sectionId ≠ y.start.sectionId ∨ x.stop ≤ y.start.value ∨ y.stop ≤ x.start.value ∨
    (x.start.sectionId ≠ .info ∧ x.start = y.start ∧ x.size = y.size)
  deriving Decidable

/-- Prove total coverage by checking boundaries, without enumerating bytes. -/
def Tiles (es : List Entry) (limit : Nat) : Prop :=
  (∀ x ∈ es, 0 < x.size ∧ x.stop ≤ limit) ∧
  (es.map (·.start.value)).Nodup ∧
  (∀ x ∈ es, ∀ y ∈ es, x ≠ y → x.stop ≤ y.start.value ∨ y.stop ≤ x.start.value) ∧
  (0 < limit → ∃ x ∈ es, x.start.value = 0) ∧
  ∀ x ∈ es, x.stop < limit → ∃ y ∈ es, y.start.value = x.stop
  deriving Decidable

structure Directory where
  cu : Index
  tu : Index
  deriving Repr, DecidableEq

def Directory.index (d : Directory) : Kind → Index
  | .cu => d.cu
  | .tu => d.tu

def Directory.entries (d : Directory) : List Entry := d.cu.entries ++ d.tu.entries

def Directory.units (d : Directory) : List Entry :=
  d.entries.filter (·.start.sectionId == .info)

/-- Auxiliary extents forget the row identity so exact sharing counts once. -/
def Directory.extents (d : Directory) (s : Section) : List Entry :=
  ((d.entries.filter (·.start.sectionId == s)).map fun x =>
    { x with signature := 0 }).eraseDups

/-- All cells of both indexes are checked. Require dense, unpadded auxiliary
sections in this profile. The merged string pool is deliberately not a column. -/
def Directory.Whole (d : Directory) (sections : Sections) : Prop :=
  (∀ x ∈ d.entries, x.Backed sections) ∧ d.entries.Pairwise Entry.Compatible ∧
    Tiles d.units ((sections .info).map ByteArray.size |>.getD 0) ∧
    ∀ s ∈ Kind.cu.allowed, s ≠ .info →
      Tiles (d.extents s) ((sections s).map ByteArray.size |>.getD 0)
  deriving Decidable

/-- Supplied object and already located sections. Absence of a TU index
is allowed only when the CU index alone accounts for the info section. -/
structure Input where
  objectId : Nat
  endian : Endian
  sections : Sections
  cuIndex : ByteArray
  tuIndex : Option ByteArray

def Directory.Encoded (d : Directory) (src : Input) : Prop :=
  d.cu.Encoded .cu src.endian src.cuIndex ∧
  (match src.tuIndex with
    | none => d.tu = {}
    | some bs => d.tu.Encoded .tu src.endian bs) ∧ d.Whole src.sections

def directory (src : Input) : Except Issue Directory := do
  let cu ← Index.decode .cu src.endian src.cuIndex
  let tu ← match src.tuIndex with
    | none => pure {}
    | some data => Index.decode .tu src.endian data
  let d := Directory.mk cu tu
  if d.Whole src.sections then return d
  else throw (.malformed "package extent, overlap or uncovered unit")

/-- CU IDs and TU signatures are separate domains, even at the same numeric key. -/
structure Key where
  kind : Kind
  signature : Nat
  deriving Repr, DecidableEq

def Directory.keys (d : Directory) : List Key :=
  d.cu.rows.toList.map (Key.mk .cu) ++ d.tu.rows.toList.map (Key.mk .tu)

def Directory.cell? (d : Directory) (key : Key) (s : Section) : Option Entry :=
  match candidates (d.index key.kind).entries key.signature s with
  | [x] => some x
  | _ => none

/-- Translate a nonempty interval in the selected column. No offset in
a neighboring contribution can supply missing bytes. -/
def Directory.translate? (d : Directory) (key : Key) (off : Offset) (width : Nat) :
    Option Offset := do
  let x ← d.cell? key off.sectionId
  guard (0 < width ∧ off.value + width ≤ x.size)
  return ⟨off.sectionId, x.start.value + off.value⟩

/-- Info sees zero-based partitions. Only the merged string pool is global.
Missing local columns never fall back to whole package sections. -/
def Directory.partition (d : Directory) (key : Key) (sections : Sections) : Sections := fun s =>
  if s = .str then sections .str else do
    let x ← d.cell? key s
    let data ← sections s
    guard (0 < x.size ∧ x.stop ≤ data.size)
    return data.extract x.start.value x.stop

end Silmaril.Dwarf.Package
