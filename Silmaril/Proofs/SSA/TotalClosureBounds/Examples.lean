module

public import Silmaril.SSA.TotalClosureBounds.Invariant.Thms
public import Silmaril.SSA.UniformTotal.Example.Thms
public import Silmaril.SSA.RunEffectInvariant.Thms

/-! Independent Silmaril proofs for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/total-runs.md` §10.5 at
`60339516e2b6f1faa0aac140207081adfca4c53e`. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.TotalBounds.Example.Proofs.Closure

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open scoped Pointwise ProdAlg

theorem done_below : (SSA.Ref.scTotBelow T).ValidReg out done pre := by
  intro γ
  obtain ⟨b, hb⟩ := done_total γ
  exact pointwise_below Heap.w1 (fun q hq => ⟨b, hb q hq⟩)

theorem not_done_cl : ¬ (SSA.Ref.scTotCl T).ValidReg goal done start := by
  intro h
  let γ : (model ℕ).env Γ := ((), 0)
  let q := holding 0 before
  let D : Finset ℕ := supp γ ∪ supp q.1
  have v : ValidP (goal.at γ) D (done.den γ) q :=
    SSA.Ref.scTotCl_safe_validP (h γ q (start_mem γ) D Finset.subset_union_left Finset.subset_union_right)
  obtain ⟨_, _, O', hm⟩ := LeRet.mem_post (fits (l := K) before)
    (LeR.refl (v.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)) :
      LeRet (model ℕ).Mt T.sem D (done.den γ) (Tree.ret ()) q.1) v
  rw [goal_empty] at hm
  exact hm

theorem closure_counterexample :
    (∀ γ : (model ℕ).env Γ, ∀ q ∈ pre.sat γ, ∀ D,
      HasStart (model ℕ).sig ((model ℕ).lab K) T.sem D q.1) ∧
    (SSA.Ref.scTotBelow T).ValidReg out done pre ∧
    V4b3f8f5b.SC.CEffRegR out done pre Fx.one ∧ Fx.one.ro ∧
    ¬ (SSA.Ref.scTotBelow T).ValidReg goal done start ∧
    ¬ (SSA.Ref.scTotCl T).ValidReg goal done start := by
  refine ⟨?_, done_below, done_effect, trivial,
    fun h => not_done_cl (fun γ => SSA.Ref.scTotBelow_validAt_cl (h γ)), not_done_cl⟩
  rintro γ q rfl D
  exact fits before

end SSA.Pool.TotalBounds.Example.Proofs.Closure

namespace SSA.RunEffects.TotalInvariant.Proofs.Closure

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open scoped Pointwise ProdAlg

local instance : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

private theorem pre_shape {γ : (model ℕ).env Γ} {q : LPart ℕ (Heap ℕ) T.Fml}
    (h : q ∈ pre.sat γ) : ∃ a, q.1 = SSA.Std.statePart a := by
  obtain ⟨v, f, hv, hf, hj⟩ := h
  have hh : Join v.1 emp q.1 := hf.1 ▸ hj.1
  rw [join_func hh (join_emp v.1)]
  rw [zero, cellF_assn] at hv
  exact ⟨v.1.1, Prod.ext rfl hv.2.1⟩

theorem pre_fits {γ : (model ℕ).env Γ} {q : LPart ℕ (Heap ℕ) T.Fml}
    (hq : q ∈ pre.sat γ) (D : Finset ℕ) :
    Pool.HasStart (model ℕ).sig ((model ℕ).lab K) T.sem D q.1 := by
  obtain ⟨a, ha⟩ := pre_shape hq
  rw [ha]
  let E := D ∪ supp (SSA.Std.statePart a)
  refine ⟨.still _ emp, inferInstance, insert 0 E, .unit, 0, ⟨FMap.empty, FMap.empty⟩, none,
    Finset.subset_union_left.trans (Finset.subset_insert ..),
    Pool.start_still (by simp [supp_emp]) (by simp)
      (Finset.subset_union_right.trans (Finset.subset_insert ..)), ?_⟩
  exact ⟨_, Pool.fitsAt_closed (w := a) (join_emp _)⟩

theorem strengthened_below : (SSA.Ref.scTotBelow T).ValidReg target parallel start := by
  intro γ
  have pw := Pool.TotalBounds.below_pointwise_held (J := inv.sat γ) (F := (Assn.emp : CAssn T Γ).sat γ)
    Heap.w1 thr_noHeld (SSA.Ref.scTot_validAt_below (counterexample.1 γ))
    (fun q hq => by
      obtain ⟨a, ha⟩ := pre_shape hq.1
      obtain ⟨m, O, hok⟩ := SSA.Ref.exists_allows q.2
      exact .inr ⟨m, O, hok, ha.symm ▸ (SSA.Std.noHeld_statePart a).heldInv⟩)
    (fun q hq => (counterexample.2.1 .ro trivial γ q hq.1 _
      Finset.subset_union_left Finset.subset_union_right).2)
    (fun q hq => pre_fits hq.1 _)
  exact Pool.TotalBounds.pointwise_below Heap.w1 pw

end SSA.RunEffects.TotalInvariant.Proofs.Closure
