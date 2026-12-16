module

public import Silmaril.SSA.SQLite.CallsABI.Nominal.Defs

/-! Checked layout descriptions for ordinary aligned records on LP64.
Declare embedded records later in the list. Pointers need only their
nominal sort, so recursive and opaque pointees need no unfolding.
-/

@[expose] public section
namespace Silmaril.SSA.SQLite.CallsABI.Nominal

structure Extent where
  size : Nat
  align : Nat
  deriving DecidableEq, Repr

def Extent.valid (x : Extent) : Prop :=
  0 < x.size ∧ 0 < x.align ∧ x.align &&& (x.align - 1) = 0 ∧ x.align ∣ x.size
  deriving Decidable

def Extent.contains (parent child : Extent) (offset : Nat) : Prop :=
  child.valid ∧ child.align ∣ parent.align ∧ child.align ∣ offset ∧
    offset + child.size ≤ parent.size
  deriving Decidable

inductive Storage where
  | scalar (ty : Ty)
  | embedded (tag : String)
  deriving DecidableEq, Repr

structure Field where
  name : String
  offset : Nat
  storage : Storage
  deriving DecidableEq, Repr

structure Record where
  name : String
  extent : Extent
  fields : List Field
  deriving DecidableEq, Repr

abbrev LayoutEnv := List Record

/-- Embedded objects need the named layout. Scalar fields, including
pointers back to an enclosing record, need an allowed body sort. -/
def Storage.extent? (types : TypeEnv) (layouts : LayoutEnv) : Storage → Option Extent
  | .scalar t =>
    let n := t.erase.width / 8
    if t ∈ types ∧ t.valid then some ⟨n, n⟩ else none
  | .embedded tag => (layouts.find? fun r => r.name == tag).map Record.extent

def Field.fits (types : TypeEnv) (layouts : LayoutEnv) (parent : Extent) (f : Field) : Bool :=
  match f.storage.extent? types layouts with
  | none => false
  | some child => !f.name.isEmpty && decide (parent.contains child f.offset)

/-- Require fields in address order without overlap. Padding is allowed. -/
def Record.valid (types : TypeEnv) (layouts : LayoutEnv) (r : Record) : Prop :=
  r.name ≠ "" ∧ r.name ∉ layouts.map Record.name ∧ r.extent.valid ∧
    (r.fields.map Field.name).Nodup ∧ r.fields.all (Field.fits types layouts r.extent) = true ∧
    r.fields.Pairwise (fun a b =>
      a.offset + ((a.storage.extent? types layouts).map Extent.size).getD 0 ≤ b.offset)
  deriving Decidable

/-- This order permits cycles through pointers but prevents by-value cycles. -/
def layoutsOK (types : TypeEnv) : LayoutEnv → Bool
  | [] => true
  | r :: rest => decide (r.valid types rest) && layoutsOK types rest

/-- The client supplies allocation identities and a live block table.
Erasing an address cannot reconstruct the identity or revive a dead block. -/
structure Block where
  base : Nat
  size : Nat
  deriving DecidableEq, Repr

structure Location (Id : Type) where
  allocation : Id
  offset : Nat

def Location.member {Id : Type} (x : Location Id) (offset : Nat) : Location Id :=
  ⟨x.allocation, x.offset + offset⟩

def Location.address {Id : Type} (x : Location Id) (block : Block) : Nat :=
  block.base + x.offset

/-- Physical validity relative to a supplied live allocation. Effective type,
ownership, aliasing, initialized bytes and permissions remain external. -/
def Location.within {Id : Type} (x : Location Id) (live : Id → Option Block)
    (block : Block) (obj : Extent) : Prop :=
  live x.allocation = some block ∧ 0 < block.base ∧ block.base + block.size ≤ 2^64 ∧
    x.offset + obj.size ≤ block.size ∧ obj.align ∣ x.address block

def Location.pointer {Id : Type} (x : Location Id) (block : Block) (tag : String) :
    Val (.ptr tag) := ⟨BitVec.ofNat 64 (x.address block)⟩

end Silmaril.SSA.SQLite.CallsABI.Nominal
