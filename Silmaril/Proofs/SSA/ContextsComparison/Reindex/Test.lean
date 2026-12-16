module

public import Silmaril.SSA.ContextsComparison.Reindex.Defs
import Silmaril.Proofs.SSA.ContextsComparison.Choice

/-! # A distinguishing closed test for the two original typed substitutions -/

public section

namespace SSA.ContextsComparison.Reindex.Proofs

open Nom Ref SepAlg SSA.Std
open scoped ProdAlg

noncomputable section

local notation "M" => Model.Mt (model ℤ)
local notation "W" => Heap ℤ

private local instance : SepAlg (Tok ℤ T.Fml) :=
  (inferInstance : NomSepAlg ℤ (Tok ℤ T.Fml)).toSepAlg
private local instance : SepAlg (Part ℤ (Heap ℤ) T.Fml) :=
  (inferInstance : NomSepAlg ℤ (Part ℤ (Heap ℤ) T.Fml)).toSepAlg

private theorem ret_done :
    (St.init (Tree.ret () : Tree (thrSig ℤ (model ℤ).sig).R Unit)).Done () := by
  have main : (St.init (Tree.ret () : Tree (thrSig ℤ (model ℤ).sig).R Unit)).tree Thr.main =
      some (Tree.ret ()) := St.tree_init_main ⟨∅, fun π _ => Tree.smul_ret π ()⟩
  refine St.done_iff.mpr ⟨main, fun i c hi => ?_⟩
  have mem := St.mem_threads.mpr ⟨_, hi⟩
  rw [St.threads_init, Finset.mem_singleton] at mem
  subst i
  exact .inl ⟨(), Option.some.inj (hi.symm.trans main)⟩

theorem observations (γ : (model ℤ).env Δ) (w : W) :
    (M).withSched.out (run (St.init (Tree.forget (finish.den γ)))) w =
        some {some (Res.mk ∅ ((), w))} ∧
      ∃ O, (M).withSched.out (run (St.init (Tree.forget (repeatForever.den γ)))) w = some O ∧ none ∈ O := by
  constructor
  · change (M).withSched.out (run (St.init (Tree.forget (Tree.ret () : T.Tr Unit)))) w = _
    rw [Tree.forget_ret, run_done ret_done, Machine.out_ret]
  · let c : T.Tr Unit := ⊥
    have safe : Pool.SafeRet M T.sem ∅ c (emp, emp) := Machine.safeD_bot _ _ _ _
    have he : supp (emp : W) ⊆ (∅ : Finset ℤ) := by rw [supp_emp]
    have no := Pool.safeD_not_faults mt_equivariant Heap.w1 safe he (join_comm (join_emp w))
    rw [ContextsComparison.Proofs.den_repeat]
    refine ⟨_, Pool.out_eq_some no, .inr ⟨?_, rfl⟩⟩
    apply Machine.diverges_of_poolDiverges mt_equivariant
    refine ⟨fun σ _ => σ.tree Thr.main = some ⊥, ?_, fun _ _ e => .inl ⟨_, e⟩⟩
    rw [Tree.forget_bot]
    exact St.tree_init_main ⟨∅, fun π _ => Tree.smul_bot π⟩

theorem distinguishes :
    ¬ Pool.Fill.CtxEq M T.sem (regTy (L Δ) pre) ∅ (regFill finish) (regFill repeatForever) := by
  intro eq
  let w : W := Heap.single 1 (.num 0)
  let γ : (model ℤ).env Δ := (arg, ())
  let p : Part ℤ (Heap ℤ) T.Fml := (w, emp)
  let D := supp (𝔸 := ℤ) (γ, Obs.none) ∪ supp p ∪ supp w
  have pre₀ : (p, Obs.none) ∈ pre.sat γ := by
    refine .inl ⟨?_, rfl, rfl⟩
    rw [cell, mem_pt, val_var_s, Std.val_var_z, val_numT]
  have h : Pool.Holed (X := Unit) M T.sem (regTy (L Δ) pre) (fun r => r .unit (γ, Obs.none))
      (fun _ => Set.univ) (fun _ => ∅) D p :=
    .hole (join_emp _) pre₀ (Finset.subset_union_left.trans Finset.subset_union_left)
      (Finset.subset_union_right.trans Finset.subset_union_left) (fun _ => Set.subset_univ _)
  have he : supp (emp : W) ⊆ D := by rw [supp_emp]; exact Finset.empty_subset _
  have e := eq.2.2 Unit _ _ D w emp w h (Finset.empty_subset _) Finset.subset_union_right he (join_emp w)
  obtain ⟨ret, O, loop, div⟩ := observations γ w
  have same := Option.some.inj (loop.symm.trans (e.symm.trans ret))
  rw [same, Set.mem_singleton_iff] at div
  cases div

end

end SSA.ContextsComparison.Reindex.Proofs
