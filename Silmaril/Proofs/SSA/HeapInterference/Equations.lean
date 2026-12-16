module

public import Silmaril.SSA.HeapInterference.Pool
public import Silmaril.SSA.OuterSoundness.Thms

public section

namespace SSA.HeapInterference.Proofs

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem Counterexample.symm {p : Option ℕ} {n : ℕ} {r s : Region 𝔸}
    (h : Counterexample p n r s) : Counterexample p n s r := by
  exact ⟨h.right, h.left, fun e => h.separated
    (fun γ q hq D hγ hD => (e γ q hq D hγ hD).symm)⟩

theorem Counterexample.not_derivable {p : Option ℕ} {n : ℕ} {r s : Region 𝔸}
    (h : Counterexample p n r s) (b : Bool) (L : LTyR (thr 𝔸).parts ctx (.arr .unit)) :
    ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg b L r s (liftA (thr 𝔸) (cell 𝔸 p))) := by
  exact fun d => h.separated (OuterSoundness.region d).2.2

theorem exhale_inhale (n : ℕ) :
    Counterexample (some n) n (CTm.havoc (cell 𝔸 (some n)) (done 𝔸)) (done 𝔸) := by
  let l : 𝔸 := Classical.choice (inferInstance : Nonempty 𝔸)
  have hd := done_typed (𝔸 := 𝔸) .part n
  refine ⟨⟨_, refill_typed (some n) (some n) hd⟩, ⟨_, hd⟩, ?_⟩
  exact release_not_poolEq l (some n) (den_refill _ _ _ (den_done _)) (den_done _)
    (takeBack_support l _ (done_support l)) (done_support l)
    (return_excludes l _ (mem_dom_single _ _) _)

theorem write_refill (n : ℕ) :
    Counterexample none n (write 𝔸 n) (refill none (some n) (done 𝔸)) := by
  let l : 𝔸 := Classical.choice (inferInstance : Nonempty 𝔸)
  apply Counterexample.symm
  refine ⟨⟨_, refill_typed none (some n) (done_typed .part n)⟩, ⟨_, write_typed .part n⟩, ?_⟩
  exact release_not_poolEq l none (den_refill _ _ _ (den_done _)) (den_write _ n)
    (takeBack_support l _ (done_support l)) (store_support l n)
    (store_excludes l n _ (mem_dom_single _ _) _)

theorem havoc_write (n : ℕ) :
    Counterexample none n (CTm.havoc (cell 𝔸 none) (write 𝔸 n)) (write 𝔸 n) := by
  let l : 𝔸 := Classical.choice (inferInstance : Nonempty 𝔸)
  have hw := write_typed (𝔸 := 𝔸) .part n
  refine ⟨⟨_, refill_typed none none hw⟩, ⟨_, hw⟩, ?_⟩
  exact release_not_poolEq l none (den_refill _ _ _ (den_write _ n)) (den_write _ n)
    (takeBack_support l _ (store_support l n)) (store_support l n)
    (store_excludes l n _ (mem_dom_single _ _) _)

theorem competitor_typed :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .part (target 𝔸 0) (competitor 𝔸) .emp (Fx.both Fx.none Fx.one)) := by
  refine CDer.inhale (𝓔 := eff 𝔸) (F := .emp) (ε := Fx.one) ?_
  rw [wk_emp, star_emp]
  exact CDer.exit .part (.var .z) (Fx.le_refl _) fun _ _ h => h

theorem den_competitor (γ : (model 𝔸).env ctx) :
    (competitor 𝔸).den γ = Tree.thrF (waiting γ.2).1 := by
  rw [competitor, den_inhale, family_eq]
  change Tree.bind _ _ = Tree.thrF (Tree.op (inhaleA .unit (family γ.2 (some 0))))
  conv_rhs => rw [← Tree.bind_ret (Tree.thrF _)]
  congr 1

end SSA.HeapInterference.Proofs
