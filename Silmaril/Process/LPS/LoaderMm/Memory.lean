module

public import Silmaril.Process.LPS.Machines.ProcessMemory

/-! The byte and permission footprint of an LPS memory effect. -/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Process.LPS.Machines

open Silmaril.Process (Memory Access)

abbrev outsideRange (base size addr : Nat) : Prop :=
  addr < base ∨ base + size ≤ addr

/-- Byte operations use word addresses even when an effect crosses the word boundary. -/
abbrev outsideWrapping (base size addr : Nat) : Prop :=
  ∀ k < size, (base + k) % 2 ^ 64 ≠ addr

structure MemoryEffectFrame (eff : SyscallEffect) (addr : Nat) : Prop where
  unmapRegions : ∀ u ∈ eff.unmaps, outsideRange u.1.toNat u.2.toNat addr
  unmapBytes : ∀ u ∈ eff.unmaps, outsideWrapping u.1.toNat u.2.toNat addr
  zeroRegions : ∀ z ∈ eff.zeros, outsideRange z.1.toNat z.2.toNat addr
  zeroBytes : ∀ z ∈ eff.zeros, outsideWrapping z.1.toNat z.2.toNat addr
  copies : ∀ c ∈ eff.copies, outsideWrapping c.dst.toNat c.len.toNat addr
  writes : ∀ w ∈ eff.writes, outsideWrapping w.1.toNat w.2.length addr
  protects : ∀ p ∈ eff.protects, outsideRange p.addr.toNat p.len.toNat addr

/-- Pointwise agreement on backing bytes and all three permissions. -/
def SameMemoryAt (before after : Memory) (addr : Nat) : Prop :=
  after.bytes.get? addr = before.bytes.get? addr ∧
    ∀ access : Access, after.permits access addr = before.permits access addr

theorem SameMemoryAt.refl (mem : Memory) (addr : Nat) : SameMemoryAt mem mem addr :=
  ⟨rfl, fun _ => rfl⟩

theorem SameMemoryAt.trans {a b c : Memory} {addr : Nat}
    (h₁ : SameMemoryAt a b addr) (h₂ : SameMemoryAt b c addr) : SameMemoryAt a c addr :=
  ⟨h₂.1.trans h₁.1, fun access => (h₂.2 access).trans (h₁.2 access)⟩

end Silmaril.Process.LPS.Machines
