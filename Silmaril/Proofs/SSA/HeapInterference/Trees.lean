module

public import Silmaril.SSA.HeapInterference.Typing

public section

namespace SSA.HeapInterference.Proofs

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem den_done (γ : (model 𝔸).env ctx) :
    (done 𝔸).den γ = Tree.thrF (Tree.ret PUnit.unit : Code 𝔸) := by
  rw [Tree.thrF_ret]
  simp only [done, CTm.retUnit, CTm.den, Model.val]

theorem den_write (γ : (model 𝔸).env ctx) (n : ℕ) :
    (write 𝔸 n).den γ = Tree.thrF (store γ.2 n) := by
  rw [write, den_op, store, Tree.thrF_bind]
  have hv : (model 𝔸).val (.pair (.var .z) (numT n)) γ = (γ.2, Val.num n) := by
    simp only [Model.val, Model.var, val_numT]
  rw [hv]
  congr 1
  funext x
  rw [Tree.thrF_ret]
  simp only [CTm.den, Model.val]

theorem den_refill (γ : (model 𝔸).env ctx) (p q : Option ℕ) {r : Region 𝔸} {k : Code 𝔸}
    (hr : r.den γ = Tree.thrF k) :
    (refill p q r).den γ = Tree.thrF (giveUp γ.2 p (takeBack γ.2 q k)) := by
  rw [refill, den_exhale, giveUp, Tree.thrF_bind, family_eq]
  congr 1
  funext a
  change (CTm.inhale .unit (cell 𝔸 q).wk.wk r.wk.wk : CTm (thr 𝔸) (.unit :: ctx) _ _).den (γ, a) = _
  rw [den_inhale, takeBack, Tree.thrF_bind]
  have hq : (((cell 𝔸 q).wk (A := .unit)).wk (A := .unit)).fam (γ, a) = family γ.2 q :=
    family_eq γ q
  rw [hq]
  congr 1
  funext b
  change (r.wk.wk : CTm (thr 𝔸) (.unit :: .unit :: ctx) _ _).den ((γ, a), b) = _
  rw [CTm.den_wk, CTm.den_wk, hr]

theorem family_support (l : 𝔸) (p : Option ℕ) : supp (family l p) ⊆ {l} := by
  cases p with
  | none => exact supp_ptAnyF l
  | some n => simpa [family, Val.supp_num] using supp_ptF l (.num n)

theorem done_support (l : 𝔸) : Supports (↑({l} : Finset 𝔸) : Set 𝔸) (Tree.ret .unit : Code 𝔸) := by
  exact Machine.supports_ret_of_supp (by rw [supp_punit]; exact Finset.empty_subset _)

theorem store_support (l : 𝔸) (n : ℕ) : Supports (↑({l} : Finset 𝔸) : Set 𝔸) (store l n) := by
  refine supports_bind' ?_ (fun π hπ _ => done_support l π hπ)
  exact supports_writeT (Finset.mem_singleton_self _) (by simp [Val.supp_num])

theorem takeBack_support (l : 𝔸) (q : Option ℕ) {k : Code 𝔸}
    (hk : Supports (↑({l} : Finset 𝔸) : Set 𝔸) k) :
    Supports (↑({l} : Finset 𝔸) : Set 𝔸) (takeBack l q k) := by
  exact supports_bind' (Machine.supports_inhaleT (family_support l q)) (fun π hπ _ => hk π hπ)

theorem giveUp_support (l : 𝔸) (p : Option ℕ) {k : Code 𝔸}
    (hk : Supports (↑({l} : Finset 𝔸) : Set 𝔸) k) :
    Supports (↑({l} : Finset 𝔸) : Set 𝔸) (giveUp l p k) := by
  exact supports_bind' (Machine.supports_exhaleT (family_support l p)) (fun π hπ _ => hk π hπ)

end SSA.HeapInterference.Proofs
