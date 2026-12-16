module

public import Silmaril.Machine.Allocation.Defs
public import Silmaril.X86.Basic

/-! A restricted libc heap lift into the existing allocation-history
semantics. The family and capability are fixed to one process arena.
Object identity is a generation number, separate from the address. -/

@[expose] public section
namespace Silmaril.Machine.MachineIR.External
open Silmaril.X86 (Word)

abbrev History := Allocation.State Unit Nat Unit Unit

/-- This bounded import profile accepts positive requests up to this many
bytes. The abstract allocation rules are parametric in the ceiling. -/
def requestCeiling : Nat := 2147483391

def scope : Allocation.Scope requestCeiling Unit Unit := ⟨(), (), requestCeiling, Nat.le_refl _⟩

structure Extent where
  addr : Word
  size : Nat
  name : Nat
  deriving DecidableEq, Repr

def Extent.disjoint (a b : Extent) : Bool :=
  a.addr.toNat + a.size ≤ b.addr.toNat || b.addr.toNat + b.size ≤ a.addr.toNat

structure Heap where
  live : List Extent := []
  history : History := ⟨(), ∅⟩

def Heap.at? (h : Heap) (p : Word) : Option Extent :=
  h.live.find? fun e => e.addr == p

/-- A transition includes a proof for the finite *abstract* allocation
history. Mapping/byte obligations on the concrete allocator are separate. -/
structure Grant (h : Heap) where
  call : Allocation.Call Nat
  reply : Allocation.Reply Nat
  after : Heap
  step : Allocation.Step scope call h.history reply after.history

/-- A valid returned address is non-null, 16-byte aligned and disjoint
from all other live extents. Sizes here count requested, not usable, bytes. -/
def fits (e : Extent) (others : List Extent) : Bool :=
  e.addr != 0 && e.addr.toNat % 16 == 0 && e.addr.toNat + e.size ≤ 2^64 &&
    others.all e.disjoint

def malloc (h : Heap) (fresh n : Nat) (p : Word) : Option (Grant h) :=
  if pos : 0 < (Int.ofNat n) then
    if p = 0 then some ⟨.malloc n, .pointer none, h, .mallocFailure pos⟩
    else if ok : n ≤ scope.maxRequest ∧ h.history.lookupAllocation fresh = none then
      let e : Extent := ⟨p, n, fresh⟩
      if fits e h.live then
        let block := scope.block n n pos (Nat.le_refl n)
        some ⟨.malloc n, .pointer (some fresh),
          ⟨e :: h.live, h.history.writeAllocation fresh (.live block)⟩,
          .mallocSuccess pos ok.1 (Nat.le_refl n) ok.2⟩
      else none
    else none
  else none

def free (h : Heap) (p : Word) : Option (Grant h) := do
  if p = 0 then return ⟨.free none, .freed, h, .freeNull⟩
  let e ← h.at? p
  match eq : h.history.lookupAllocation e.name with
  | some (.live block) =>
    guard (block.requested == e.size)
    return ⟨.free (some e.name), .freed,
      ⟨h.live.erase e, h.history.writeAllocation e.name (.freed ())⟩,
      .freeLive ⟨eq, rfl, rfl⟩⟩
  | _ => none

/-- A null old pointer normalizes to malloc. Size zero is outside this
libc profile. A failed positive resize keeps the old allocation. -/
def realloc (h : Heap) (fresh : Nat) (old : Word) (n : Nat) (p : Word) : Option (Grant h) := do
  if old = 0 then return ← malloc h fresh n p
  let e ← h.at? old
  match eq : h.history.lookupAllocation e.name with
  | some (.live block) =>
    guard (block.requested == e.size)
    let owned : Allocation.OwnsAt scope h.history e.name block := ⟨eq, rfl, rfl⟩
    if pos : 0 < (Int.ofNat n) then
      let call := Allocation.Call.realloc (some e.name) n
      if p = 0 then return ⟨call, .pointer none, h, .reallocFailure pos owned⟩
      if limit : n ≤ scope.maxRequest then
        let others := h.live.erase e
        let b := scope.block n n pos (Nat.le_refl n)
        if p = old then
          let resized : Extent := ⟨p, n, e.name⟩
          guard (fits resized others)
          return ⟨call, .pointer (some e.name),
            ⟨resized :: others, h.history.writeAllocation e.name (.live b)⟩,
            .reallocInPlace pos limit (Nat.le_refl n) owned⟩
        else if unused : h.history.lookupAllocation fresh = none then
          let moved : Extent := ⟨p, n, fresh⟩
          guard (fits moved h.live)
          let retired := h.history.writeAllocation e.name (.freed ())
          return ⟨call, .pointer (some fresh),
            ⟨moved :: others, retired.writeAllocation fresh (.live b)⟩,
            .reallocMoved pos limit (Nat.le_refl n) owned unused⟩
        else none
      else none
    else none
  | _ => none

end Silmaril.Machine.MachineIR.External
