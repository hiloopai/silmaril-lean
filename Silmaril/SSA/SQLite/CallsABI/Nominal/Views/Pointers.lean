module

public import Silmaril.SSA.SQLite.CallsABI.Nominal.Views.Defs

/-! # Checked reconstruction of data pointers

The external context supplies allocation identity, effective type and
permissions, indexed by address space. The checker cannot derive them
from bits. The original descriptor is metadata in the void view.
-/

@[expose] public section
namespace Silmaril.SSA.SQLite.CallsABI.Nominal

/-- Required span and alignment, and access obligations when non-null. -/
structure PtrSpec where
  tag : String
  space : Nat
  extent : Extent
  nullable : Bool
  read : Bool
  write : Bool
  deriving DecidableEq, Repr

/-- A forward or opaque pointee has no record here. Its required span
must still be justified by the external object and permission checks. -/
def PtrSpec.WF (spec : PtrSpec) (d : Dialect) : Prop :=
  d.WF ∧ Ty.ptr spec.tag ∈ d.body.types ∧ spec.extent.valid ∧
    ∀ r ∈ d.layouts, r.name = spec.tag → r.extent = spec.extent
  deriving Decidable

/-- Trusted inputs for one snapshot. Access checks range over the full
requested span beginning at the allocation-relative offset. -/
structure PtrContext (Id : Type) where
  live : Nat → Id → Option Block
  objectAt : Nat → Location Id → String → Extent → Bool
  readable : Nat → Location Id → Nat → Bool
  writable : Nat → Location Id → Nat → Bool

structure DataPtr (Id : Type) (tag : String) where
  bits : BitVec 64
  origin : Option (Location Id)
  metadata : PtrSpec

variable {Id : Type} {tag : String}

def DataPtr.voidPtr (p : DataPtr Id tag) : DataPtr Id "void" :=
  ⟨p.bits, p.origin, p.metadata⟩

def DataPtr.value (p : DataPtr Id tag) : Val (.ptr tag) := ⟨p.bits⟩

instance (x : Location Id) (live : Id → Option Block) (block : Block) (extent : Extent) :
    Decidable (x.within live block extent) := by
  unfold Location.within
  infer_instance

def PtrContext.fits (ctx : PtrContext Id) (spec : PtrSpec) (bits : BitVec 64)
    (x : Location Id) (block : Block) : Prop :=
  x.within (ctx.live spec.space) block spec.extent ∧ bits.toNat = x.address block ∧
    ctx.objectAt spec.space x spec.tag spec.extent = true ∧
    (spec.read = true → ctx.readable spec.space x spec.extent.size = true) ∧
    (spec.write = true → ctx.writable spec.space x spec.extent.size = true)
  deriving Decidable

/-- Check an erased or typed packet against the *expected original* spec.
Absence of provenance is accepted only for a permitted null. -/
def PtrContext.check (ctx : PtrContext Id) (d : Dialect) (spec : PtrSpec)
    (bits : BitVec 64) (origin : Option (Location Id)) (metadata : PtrSpec) : Bool :=
  decide (spec.WF d ∧ metadata = spec) &&
    match origin with
    | none => bits == 0 && spec.nullable
    | some x => (ctx.live spec.space x.allocation).any fun block =>
      decide (ctx.fits spec bits x block)

def DataPtr.valid (d : Dialect) (ctx : PtrContext Id) (spec : PtrSpec)
    (p : DataPtr Id spec.tag) : Prop :=
  ctx.check d spec p.bits p.origin p.metadata = true
  deriving Decidable

/-- The result includes a proof in the current context. There is no
operation that recovers allocation identity from a machine address. -/
def reconstruct? (d : Dialect) (ctx : PtrContext Id) (spec : PtrSpec)
    (p : DataPtr Id "void") : Option { q : DataPtr Id spec.tag // q.valid d ctx spec } :=
  if h : ctx.check d spec p.bits p.origin p.metadata then
    some ⟨⟨p.bits, p.origin, p.metadata⟩, h⟩
  else none

/-- A continuation using a void pointer receives evidence for the
expected typed view. A rejected conversion has no returning behavior. -/
def useVoid {W E R : Type} (d : Dialect) (ctx : PtrContext Id) (spec : PtrSpec)
    (p : DataPtr Id "void")
    (k : { q : DataPtr Id spec.tag // q.valid d ctx spec } → Rel W E R) : Rel W E R :=
  match reconstruct? d ctx spec p with
  | none => fun _ _ _ _ => False
  | some q => k q

end Silmaril.SSA.SQLite.CallsABI.Nominal
