module

public import Silmaril.SSA.Sail.Source.Examples.Defs
public import Silmaril.SSA.Sail.Source.Thms

/-! # Discharging the universal width obligation for `copyFirst` -/

public section

namespace Silmaril.Proofs.SSA.Sail.Source.Examples

open Silmaril.Sail.Source Silmaril.Sail.Source.Examples
open Silmaril.Sail.BitVec (Width)

theorem erase_typedCopyFirst (ρ : Valuation 1) (w : Width) (hn : ρ 0 = (w.val : Int)) :
    (typedCopyFirst ρ w hn).erase = copyFirst := by
  dsimp only [typedCopyFirst]
  erw [Typed.erase_cast]
  rfl

theorem copyFirst_typed :
    HasTypeUnder [.le (.lit 1) n] [.bits .dec n] copyFirst (.bits .dec (.add (.lit 1) n)) := by
  intro ρ hs
  have hpos : 1 ≤ ρ 0 := hs (.le (.lit 1) n) (by simp)
  let w : Width := ⟨(ρ 0).toNat, by omega⟩
  have hn : ρ 0 = (w.val : Int) := by dsimp [w]; omega
  have he := (typedCopyFirst ρ w hn).erase_hasType
  rw [erase_typedCopyFirst] at he
  exact ⟨_, _, .cons (.bits .dec hn) .nil, he, .bits .dec (by simp [NExp.eval, extended, hn])⟩

end Silmaril.Proofs.SSA.Sail.Source.Examples
