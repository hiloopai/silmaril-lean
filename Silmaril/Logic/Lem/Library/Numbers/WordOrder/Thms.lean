module

public import Silmaril.Logic.Lem.Library.Numbers.WordOrder.Defs
import Silmaril.Proofs.Logic.Lem.Library.Numbers.WordOrder

/-! # Agreement of the ordinary Isabelle comparisons with the HOL4 primitives -/

public section
namespace Silmaril.Logic.Lem.Library.Numbers.WordOrder

theorem equations32 (p : Profile) :
    read32 p gt32 = some gt32.value ∧ read32 p ge32 = some ge32.value ∧
      read32 p abs32 = some abs32.value :=
  Proofs.equations32 p

theorem realized32 (p : Profile) :
    ∃ d, linked32 p = .ok d ∧ gt32.Realized d.world.frame ∧
      ge32.Realized d.world.frame ∧ abs32.Realized d.world.frame :=
  Proofs.realized32 p

/-- Signed magnitude overflows exactly at the most negative input. -/
theorem exact32_iff (p : Profile) (x : BitVec 32) :
    (read32 p abs32).map (fun f => (f x).toInt) = some (x.toInt.natAbs : Int) ↔
      x ≠ BitVec.intMin 32 := by
  rw [(equations32 p).2.2]
  exact (Option.some.injEq _ _).to_iff.trans (Conversions.abs_exact_iff (by decide) x)

theorem equations64 (p : Profile) :
    read64 p gt64 = some gt64.value ∧ read64 p ge64 = some ge64.value ∧
      read64 p abs64 = some abs64.value :=
  Proofs.equations64 p

theorem realized64 (p : Profile) :
    ∃ d, linked64 p = .ok d ∧ gt64.Realized d.world.frame ∧
      ge64.Realized d.world.frame ∧ abs64.Realized d.world.frame :=
  Proofs.realized64 p

/-- Signed magnitude overflows exactly at the most negative input. -/
theorem exact64_iff (p : Profile) (x : BitVec 64) :
    (read64 p abs64).map (fun f => (f x).toInt) = some (x.toInt.natAbs : Int) ↔
      x ≠ BitVec.intMin 64 := by
  rw [(equations64 p).2.2]
  exact (Option.some.injEq _ _).to_iff.trans (Conversions.abs_exact_iff (by decide) x)

/-- The operands have opposite signed and unsigned order. -/
example (p : Profile) :
    (read32 p gt32).map (fun f => f 0#32 4294967295#32) = some true := by
  rw [(equations32 p).1]
  rfl

/-- Equality of inputs separates the two selected operators. -/
example (p : Profile) :
    (read64 p gt64).map (fun f => f 1#64 1#64) = some false ∧
    (read64 p ge64).map (fun f => f 1#64 1#64) = some true := by
  rw [(equations64 p).1, (equations64 p).2.1]
  exact ⟨rfl, rfl⟩

end Silmaril.Logic.Lem.Library.Numbers.WordOrder
