module

public import Silmaril.Dwarf.Package.Defs

/-! # Complete version 5 index images and closed lookup tables (§7.3.5) -/

@[expose] public section
namespace Silmaril.Dwarf.Package
open Wire

inductive Kind where
  | cu | tu
  deriving Repr, DecidableEq

def Kind.allowed : Kind → List Section
  | .cu => [.info, .abbrev, .line, .strOffsets, .loclists, .rnglists, .macroInfo]
  | .tu => [.info, .abbrev, .line, .strOffsets]

/-- Inverse of Table 7.1 on the admitted columns. -/
def columnId : Section → Nat
  | .info => 1
  | .abbrev => 3
  | .line => 4
  | .loclists => 5
  | .strOffsets => 6
  | .macroInfo => 7
  | .rnglists => 8
  | _ => 0

/-- Every occupied slot names its row. Each row is occupied exactly once
and reachable before the first unused slot. Signature zero is legal. -/
def Index.Hash (a : Index) : Prop :=
  a.rows.toList.Nodup ∧
  ((a.slots.toList.filter (·.row != 0)).map Slot.row).Nodup ∧
  (∀ s ∈ a.slots.toList, s.signature < 2^64 ∧ s.row < 2^32 ∧
    (if s.row = 0 then s.signature = 0 else a.rows[s.row - 1]? = some s.signature)) ∧
  ∀ i : Fin a.rows.size, probe a.slots a.rows[i.val] = some (i.val + 1)
  deriving Decidable

def Index.Matrix (a : Index) (kind : Kind) : Prop :=
  a.columns.toList.Nodup ∧ (∀ s ∈ a.columns.toList, s ∈ kind.allowed) ∧
  (∀ sig ∈ a.rows.toList, ∀ s ∈ [Section.info, .abbrev],
    (candidates a.entries sig s).length = 1) ∧
  ((a.entries.map fun x => (x.signature, x.start.sectionId)).Nodup) ∧
  ∀ x ∈ a.entries, x.signature ∈ a.rows.toList ∧ x.start.sectionId ∈ a.columns.toList ∧
    x.start.value < 2^32 ∧ 0 < x.size ∧ x.size < 2^32
  deriving Decidable

def Index.Valid (a : Index) (kind : Kind) : Prop :=
  a.Hash ∧ a.Matrix kind ∧ (a = {} ∨
    (0 < a.rows.size ∧ a.columns.size < 2^32 ∧ a.slots.size < 2^32 ∧
      3 * a.rows.size < 2 * a.slots.size ∧
      ∃ k ∈ List.range 32, a.slots.size = 2^k))
  deriving Decidable

/-- Reconstruct the dense matrix in row-major order. Missing cells are two zeroes. -/
def Index.cells (a : Index) : List (Nat × Nat) :=
  a.rows.toList.flatMap fun sig => a.columns.toList.map fun s =>
    match (candidates a.entries sig s).head? with
    | none => (0, 0)
    | some x => (x.start.value, x.size)

/-- Independent wire image, covering all octets of an index section. -/
def Index.image (a : Index) (e : Endian) : List UInt8 :=
  let word := Wire.encode e 4
  let cells := a.cells
  Wire.encode e 2 5 ++ [0, 0] ++ word a.columns.size ++ word a.rows.size ++ word a.slots.size ++
    a.slots.toList.flatMap (fun s => Wire.encode e 8 s.signature) ++
    a.slots.toList.flatMap (fun s => word s.row) ++
    a.columns.toList.flatMap (fun s => word (columnId s)) ++
    cells.flatMap (fun c => word c.1) ++ cells.flatMap (fun c => word c.2)

def Index.Encoded (a : Index) (kind : Kind) (e : Endian) (data : ByteArray) : Prop :=
  a.Valid kind ∧ data.data.toList = a.image e
  deriving Decidable

/-- Decode then check the complete image, required cells and lookup invariants. -/
def Index.decode (kind : Kind) (e : Endian) (data : ByteArray) : Except Issue Index :=
  match (readMatrix e).run (.ofBytes data) with
  | .error err => .error err
  | .ok (a, _) =>
    if a.Encoded kind e data then .ok a else .error (.malformed "invalid package index")

end Silmaril.Dwarf.Package
