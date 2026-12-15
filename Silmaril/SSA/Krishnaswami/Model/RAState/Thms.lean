module

public import Silmaril.SSA.Krishnaswami.Model.RAState.Store.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Model.RAState

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RAState.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.RA

open Nom SepAlg

namespace Store

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

theorem join_iff {h g w : Store 𝔸 𝕍} :
    Join h g w ↔ (∀ a, h.val a = none ∨ g.val a = none) ∧ w = union h g := Iff.rfl

theorem emp_val (a : 𝔸) : (SepAlg.emp : Store 𝔸 𝕍).val a = none := rfl

/-- A cell of a part is a cell of the whole. -/
theorem join_val {h g w : Store 𝔸 𝕍} (hj : Join h g w) {a : 𝔸} {c : Cell 𝔸 𝕍}
    (e : h.val a = some c) : w.val a = some c :=
  proof_join_val hj e

/-- A name of a part is not a name of the frame. -/
theorem join_none {h g w : Store 𝔸 𝕍} (hj : Join h g w) {a : 𝔸} (e : h.val a ≠ none) :
    g.val a = none := by
  rcases hj.1 a with h1 | h1
  · exact (e h1).elim
  · exact h1

/-- A change at a name that the frame does not have. -/
theorem join_put {h g w : Store 𝔸 𝕍} (hj : Join h g w) {a : 𝔸} (ha : g.val a = none)
    (o : Option (Cell 𝔸 𝕍)) : Join (h.put a o) g (w.put a o) :=
  proof_join_put hj ha o

variable [Infinite 𝔸]

/-- A name at which a store has a cell is in its support. -/
theorem val_ne_none_mem_supp (w : Store 𝔸 𝕍) {a : 𝔸} (ha : w.val a ≠ none) : a ∈ supp w :=
  proof_val_ne_none_mem_supp w ha

theorem val_eq_none {w : Store 𝔸 𝕍} {a : 𝔸} (ha : a ∉ supp (𝔸 := 𝔸) w) : w.val a = none := by
  by_contra h
  exact ha (val_ne_none_mem_supp w h)

theorem mem_supp_of_val {w : Store 𝔸 𝕍} {a : 𝔸} {c : Cell 𝔸 𝕍} (e : w.val a = some c) :
    a ∈ supp (𝔸 := 𝔸) w :=
  proof_mem_supp_of_val e

/-- A permutation that fixes the names of a store fixes each of its cells. -/
theorem smul_val_fix {π : FinPerm 𝔸} {w : Store 𝔸 𝕍} (hπ : ∀ n ∈ supp w, π n = n) {a : 𝔸}
    {c : Cell 𝔸 𝕍} (e : w.val a = some c) : π • c = c :=
  proof_smul_val_fix hπ e

/-- The names of a part are names of the whole. -/
theorem supp_le_left {h g w : Store 𝔸 𝕍} (hj : Join h g w) : supp (𝔸 := 𝔸) h ⊆ supp w :=
  proof_supp_le_left hj

/-- (W1) for stores. -/
theorem w1 : NomSepAlg.W1 𝔸 (Store 𝔸 𝕍) :=
  proof_w1

/-- A name that is new for the whole is not a name of the frame. -/
theorem frame_none {h g w : Store 𝔸 𝕍} (hj : Join h g w) {a : 𝔸} (ha : a ∉ supp w) :
    g.val a = none :=
  val_eq_none fun hin => ha (supp_le_left (join_comm hj) hin)

end Store

end SSA.RA
