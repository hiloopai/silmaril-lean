module

public import Silmaril.Proofs.SSA.ThreadLaws.Nontermination.Trees

/-! The distinguishing environment for Neel Krishnaswami's §4.13 claim.
A quiet move may change the heap if its new part still fits the pool. -/

public section

namespace Silmaril.Proofs.SSA.ThreadLaws.Nontermination

open _root_.SSA Nom Ref SepAlg Std
open Silmaril.SSA.ThreadLaws.Commute Silmaril.SSA.ThreadLaws.Nontermination
open scoped ProdAlg

noncomputable section

abbrev Share := Part ℤ (Heap ℤ) T.Fml
abbrev M := (model ℤ).Mt
abbrev Cfg := Pool.Cfg ℤ (model ℤ).sig (Heap ℤ) T.Fml Unit

local instance : SepAlg Share := (inferInstance : NomSepAlg ℤ Share).toSepAlg

theorem arg_known : supp (𝔸 := ℤ) arg ⊆ known :=
  Finset.subset_union_left.trans (Finset.subset_insert _ _)

theorem full_known : supp (𝔸 := ℤ) full ⊆ known :=
  Finset.subset_union_right.trans (Finset.subset_insert _ _)

theorem named : observer.Named known := by
  refine ⟨fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · rintro π hπ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨NomSepAlg.smul_emp π, Finset.map_empty _, Finset.map_empty _, Pool.MvLbl.smul_quiet π,
      rfl, supp_supports full π (fun a ha => hπ a (full_known ha))⟩
  · rintro _ _ _ _ _ _ ⟨_, rfl, _⟩
    exact Finset.empty_subset _
  · rintro s _ _ _ _ _ _ hD _ ⟨_, rfl, _, rfl, _, rfl⟩
    refine ⟨fun π hπ => supp_supports full π ?_, fun π _ => Pool.MvLbl.smul_quiet π⟩
    exact fun a ha => hπ a (Finset.mem_union_left _ (Finset.mem_union_left _ (hD (full_known ha))))
  · rintro _ _ _ _ _ _ ⟨_, _, _, rfl, _⟩
    exact Finset.empty_subset _

theorem start : Pool.Start observer known ⟨FMap.empty, FMap.empty⟩ 0 full none emp :=
  ⟨named, Finset.mem_insert_self _ _, Pool.Tbl.supports_iff.2
    ⟨FMap.supports_empty, FMap.supports_empty⟩, full_known, fun _ h => (nomatch h),
    fun π _ => NomSepAlg.smul_emp π⟩

private theorem exclusive {z : Share} (hj : Join full full z) : False := by
  have hd := (Heap.join_iff.1 hj.1).1
  have hm : (1 : ℤ) ∈ full.1.dom := by simp [full, statePart]
  exact Finset.disjoint_left.1 hd hm hm

theorem no_bot_step {p g : Share} {t : ℤ} {B N : Finset ℤ} {σ : Cfg}
    (hs : Pool.Step M T.sem (Pool.Cfg.closed 0 ⊥ p) g t B N σ) : False := by
  obtain rfl : t = 0 := by simpa [Pool.Cfg.closed] using hs.mem_pool
  exact hs.not_bot (FMap.val_single_self _ _)

theorem blocked : ¬ Pool.Covers M T.sem observer known (Pool.Cfg.closed 0 ⊥ full) emp full := by
  rintro ⟨D', σ', hr⟩
  rcases Relation.ReflTransGen.cases_head hr with he | ⟨_, hs | ⟨_, hm⟩, _⟩
  · have he' : (emp : Share) = full := congrArg (fun u => u.2.2) he
    exact exclusive (he' ▸ join_emp full)
  · cases hs with
    | mk _ hs _ => exact no_bot_step hs
  · cases hm with
    | mk _ hv hm hf _ =>
      obtain ⟨_, _, _, rfl, _, rfl⟩ := hv
      rw [hm.quiet_inv.1] at hf
      obtain ⟨_, hf⟩ := hf
      obtain ⟨_, hj⟩ := hf.join_env (join_comm (join_emp full)) (FMap.val_single_self _ _)
      exact exclusive hj

private theorem act : M.ActStep (freeA (1 : ℤ)) full.1 ∅ () emp := by
  refine ⟨{Res.mk ∅ ((), emp)}, ?_, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  change (model ℤ).Mt.step ⟨.inl SEOp.free, (1 : ℤ)⟩ (Heap.single 1 (.num 0)) = _
  erw [mt_step, Std.step_free, ite_eq_left (by simp), erase_single]
  rfl

theorem free_step : ∃ N, Pool.Step M T.sem (Pool.Cfg.closed 0 freed full) emp 0 ∅ N
    (Pool.Cfg.closed 0 ⊥ emp : Cfg) := by
  let σ : Cfg := Pool.Cfg.closed 0 freed full
  have ht : σ.pool.val 0 = some (freed, full) := FMap.val_single_self _ _
  have hf : Pool.FitsAt T.sem σ emp full := Pool.fitsAt_closed (join_emp full)
  obtain ⟨R, he, hj⟩ := Pool.Cfg.take_thr hf.prod ht
  obtain rfl : R = emp := join_cancel (join_comm hj) (join_comm (join_emp full))
  have hh : σ.setThr 0 ⊥ emp = Pool.Cfg.closed 0 ⊥ emp := by
    simp [σ, Pool.Cfg.closed, Pool.Cfg.setThr, Pool.fmap_single_insert]
  rw [← hh]
  exact ⟨_, Pool.Step.base ht he hj act (join_emp _)⟩

theorem reached : Pool.DivAt M T.sem observer known (Pool.Cfg.closed 0 freed full) emp full := by
  obtain ⟨N, hs⟩ := free_step
  let U := Pool.sys M T.sem observer
  let σ : Cfg := Pool.Cfg.closed 0 ⊥ emp
  let D := known ∪ N ∪ supp full.1
  have h₁ : U.step (known, Pool.Cfg.closed 0 freed full, emp) (D, σ, emp) :=
    .mk (Pool.fitsAt_closed (join_emp full)) hs (Finset.disjoint_empty_left _)
  have h₂ : U.move (D, σ, emp) true (D ∪ ∅ ∪ supp (emp : Heap ℤ), σ, full) :=
    Pool.EMove.mk (q := (emp : Share)) (q' := full) (l := .quiet) (B := ∅) (part := observer.part)
      (Pool.fitsAt_closed (join_emp (emp : Share))) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      (.quiet rfl) ⟨_, Pool.fitsAt_closed (join_comm (join_emp full))⟩ (Finset.disjoint_empty_left _)
  exact ⟨_, _, (Sys.Reach.step h₁).trans (Sys.Reach.move h₂),
    Sys.Div.of_bot ⟨0, _, FMap.val_single_self _ _⟩⟩

end

end Silmaril.Proofs.SSA.ThreadLaws.Nontermination
