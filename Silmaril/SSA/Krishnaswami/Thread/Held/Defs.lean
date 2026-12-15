module

public import Silmaril.SSA.Krishnaswami.Thread.Safe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Held.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The held cells of a part

A cell of a lock is held or not.  This file has the facts about which cells of a part are held.
`lvl` is the level of a formula.

* `HeldLe p' p`: every held cell of `p'` is a held cell of `p`, with the same formula.
  `HeldLe.refl`, `HeldLe.trans`, `HeldLe.of_tok_eq`.
* `HeldInv lvl p O`: the lockset `O` has the level of every held cell of `p`, and two held cells of
  `p` have different levels.  `HeldInv.mem`, `HeldInv.of_le`.
* `NoHeld.of_heldLe`, `NoHeld.heldInv`, `HeldInv.noHeld`: a part with no held cell.
* `held_of_join`: a held cell of a join is a held cell of one of the two parts.
* `HeldLe.of_join_left`, `HeldLe.of_join_right`, `HeldLe.of_sub`: a held cell of a part is a held
  cell of the whole.
* `heldLe_of_join_noHeld`: a part with no held cell adds no held cell.
* `noHeld_emp`, `noHeld_hdl`, `noHeld_cell_iff`, `NoHeld.join`: the parts with no held cell.
* `BigJoin.held`: a held cell of a product is a held cell of one of its parts.
* `join_cell_val_of_ne`, `join_cell_fml`: the cells of a part with a cell of `ℓ` joined to it.
* `HeldInv.acquire`: a cell that is not held is made held.  The lockset gets its level.
* `HeldInv.release`: a held cell is made not held.  The lockset loses its level.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

/-! ## The definitions -/

section Defs

variable {𝔸 : Type u} {W : Type u} {Fml : Type u} {lvl : Fml → ℕ} {p p' p'' : Part 𝔸 W Fml}
  {O : Finset ℕ} {ℓ : 𝔸} {c : LCell Fml}

/-- Every held cell of `p'` is a held cell of `p`, with the same formula. -/
def HeldLe (p' p : Part 𝔸 W Fml) : Prop :=
  ∀ ℓ c', p'.2.2.1.val ℓ = some c' → c'.held = true →
    ∃ c, p.2.2.1.val ℓ = some c ∧ c.held = true ∧ c.fml = c'.fml

/-- The lockset `O` has the level of every held cell of `p`, and two held cells of `p` have
different levels. -/
def HeldInv (lvl : Fml → ℕ) (p : Part 𝔸 W Fml) (O : Finset ℕ) : Prop :=
  (∀ ℓ c, p.2.2.1.val ℓ = some c → c.held = true → lvl c.fml ∈ O) ∧
  ∀ ℓ ℓ' c c', p.2.2.1.val ℓ = some c → p.2.2.1.val ℓ' = some c' → c.held = true → c'.held = true →
    lvl c.fml = lvl c'.fml → ℓ = ℓ'

/-- A part has its own held cells. -/
theorem HeldLe.refl (p : Part 𝔸 W Fml) : HeldLe p p := fun _ c h hh => ⟨c, h, hh, rfl⟩

end Defs

end SSA
