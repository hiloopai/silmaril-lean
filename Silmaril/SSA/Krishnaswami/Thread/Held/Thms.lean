module

public import Silmaril.SSA.Krishnaswami.Thread.Held.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.Held

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Held.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

section Defs

variable {𝔸 : Type u} {W : Type u} {Fml : Type u} {lvl : Fml → ℕ} {p p' p'' : Part 𝔸 W Fml}
  {O : Finset ℕ} {ℓ : 𝔸} {c : LCell Fml}

/-- `HeldLe` is transitive. -/
theorem HeldLe.trans (h₁ : HeldLe p'' p') (h₂ : HeldLe p' p) : HeldLe p'' p :=
  HeldLe.proof_trans h₁ h₂

/-- Two parts with the same tokens have the same held cells. -/
theorem HeldLe.of_tok_eq (h : p'.2 = p.2) : HeldLe p' p := by
  intro ℓ c k kh
  rw [h] at k
  exact ⟨c, k, kh, rfl⟩

/-- The level of a held cell is in the lockset. -/
theorem HeldInv.mem (hI : HeldInv lvl p O) (h : p.2.2.1.val ℓ = some c) (hh : c.held = true) :
    lvl c.fml ∈ O :=
  hI.1 ℓ c h hh

/-- The invariant of a part holds of a part with fewer held cells. -/
theorem HeldInv.of_le (hle : HeldLe p' p) (hI : HeldInv lvl p O) : HeldInv lvl p' O :=
  HeldInv.proof_of_le hle hI

/-! ## No held cell -/

/-- A part with fewer held cells than a part with none has none. -/
theorem NoHeld.of_heldLe (hle : HeldLe p' p) (h : NoHeld p) : NoHeld p' :=
  NoHeld.proof_of_heldLe hle h

/-- The invariant holds of a part with no held cell, for any lockset. -/
theorem NoHeld.heldInv (h : NoHeld p) : HeldInv lvl p O :=
  NoHeld.proof_heldInv h

/-- A part with the empty lockset has no held cell. -/
theorem HeldInv.noHeld (hI : HeldInv lvl p ∅) : NoHeld p :=
  HeldInv.proof_noHeld hI

end Defs

/-! ## The held cells of a join -/

section Join

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml] {lvl : Fml → ℕ} {p q z p₀ p₁ p' : Part 𝔸 W Fml} {O : Finset ℕ} {ℓ ℓ' a : 𝔸}
  {c cl : LCell Fml} {Q : Fml}

/-- A held cell of a join is a held cell of one of the two parts, with the same formula. -/
theorem held_of_join (hj : Join p q z) (h : z.2.2.1.val ℓ = some c) (hh : c.held = true) :
    (∃ c', p.2.2.1.val ℓ = some c' ∧ c'.held = true ∧ c'.fml = c.fml) ∨
      ∃ c', q.2.2.1.val ℓ = some c' ∧ c'.held = true ∧ c'.fml = c.fml :=
  proof_held_of_join hj h hh

/-- A held cell of the left part is a held cell of the join. -/
theorem HeldLe.of_join_left (hj : Join p q z) : HeldLe p z :=
  HeldLe.proof_of_join_left hj

/-- A held cell of the right part is a held cell of the join. -/
theorem HeldLe.of_join_right (hj : Join p q z) : HeldLe q z :=
  HeldLe.proof_of_join_right hj

/-- A held cell of a part is a held cell of the whole. -/
theorem HeldLe.of_sub (h : Sub p z) : HeldLe p z :=
  HeldLe.proof_of_sub h

/-- A part with no held cell adds no held cell. -/
theorem heldLe_of_join_noHeld (hj : Join p q z) (hq : NoHeld q) : HeldLe z p :=
  proof_heldLe_of_join_noHeld hj hq

/-- The unit has no held cell. -/
theorem noHeld_emp : NoHeld (emp : Part 𝔸 W Fml) :=
  proof_noHeld_emp

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
/-- A handle has no held cell. -/
theorem noHeld_hdl : NoHeld (hdl W a Q) := by
  intro ℓ c h
  have h' : (none : Option (LCell Fml)) = some c := h
  cases h'

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
/-- A cell has no held cell if it is not held. -/
theorem noHeld_cell_iff : NoHeld (cell W ℓ c) ↔ c.held = false :=
  proof_noHeld_cell_iff

/-- The join of two parts with no held cell has no held cell. -/
theorem NoHeld.join (hj : Join p q z) (hp : NoHeld p) (hq : NoHeld q) : NoHeld z :=
  NoHeld.of_heldLe (heldLe_of_join_noHeld hj hq) hp

/-- A held cell of a product is a held cell of one of its parts, with the same formula. -/
theorem BigJoin.held {ι : Type*} [DecidableEq ι] {f : ι → Part 𝔸 W Fml} {s : Finset ι}
    {x : Part 𝔸 W Fml} (hx : BigJoin f s x) (h : x.2.2.1.val ℓ = some c) (hh : c.held = true) :
    ∃ i ∈ s, ∃ c', (f i).2.2.1.val ℓ = some c' ∧ c'.held = true ∧ c'.fml = c.fml :=
  BigJoin.proof_held hx h hh

/-! ## A cell is changed -/

/-- A cell of `ℓ` joined to a part does not change the cell of another lock. -/
theorem join_cell_val_of_ne (hj : Join p₀ (cell W ℓ cl) p) (hl : ℓ' ≠ ℓ) :
    p.2.2.1.val ℓ' = p₀.2.2.1.val ℓ' :=
  proof_join_cell_val_of_ne hj hl

/-- A part with a cell of `ℓ` joined to it has the formula of that cell at `ℓ`. -/
theorem join_cell_fml (hj : Join p₀ (cell W ℓ cl) p) (h : p.2.2.1.val ℓ = some c) :
    c.fml = cl.fml :=
  proof_join_cell_fml hj h

/-- A cell is made held.  Its level is below the lockset, and the lockset gets it. -/
theorem HeldInv.acquire {p p₀ p₁ : Part 𝔸 W Fml} {ℓ : 𝔸} {cl : LCell Fml} {O : Finset ℕ}
    (hI : HeldInv lvl p O) (hj : Join p₀ (cell W ℓ cl) p)
    (hj₁ : Join p₀ (cell W ℓ (cl.setHeld true)) p₁) (hb : ∀ n' ∈ O, lvl cl.fml < n') :
    HeldInv lvl p₁ (insert (lvl cl.fml) O) :=
  HeldInv.proof_acquire hI hj hj₁ hb

/-- A held cell is made not held.  The lockset loses its level. -/
theorem HeldInv.release {p p₀ p₁ p' : Part 𝔸 W Fml} {ℓ : 𝔸} {cl : LCell Fml} {O : Finset ℕ}
    (hI : HeldInv lvl p O) (hj : Join p₀ (cell W ℓ cl) p) (hh : cl.held = true)
    (hs : Sub p₁ p₀) (hj' : Join p₁ (cell W ℓ (cl.setHeld false)) p') :
    HeldInv lvl p' (O.erase (lvl cl.fml)) :=
  HeldInv.proof_release hI hj hh hs hj'

end Join

end SSA
