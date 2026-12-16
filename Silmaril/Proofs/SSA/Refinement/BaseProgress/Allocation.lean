module

public import Silmaril.SSA.Refinement.BaseProgress.Thms
public import Silmaril.SSA.Refinement.BaseProgress.Allocation.Defs
public import Silmaril.SSA.Krishnaswami.Std.HeapAlong.Thms

/-!
# A fresh allocation step at every round of an infinite run

Independent example for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §§4.4, 4.8. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.BaseProgress.Proofs

open Nom Pool LocalOutcomes SSA.Std
open scoped ProdAlg

variable {A F : Type} [DecidableEq A] [Infinite A] [Nominal A F]
  {sem : F → Set (Part A (Heap A) F)} {D : Finset A} {p : Part A (Heap A) F}
  {v : Val A}

private theorem unfold_loop (v : Val A) :
    allocLoop v = Tree.node (⟨SEOp.alloc, v⟩ : (asig A).Act) (fun _ => allocLoop v) := by
  unfold allocLoop Ref.ImplementationMaps.repeatAction
  conv_lhs => rw [Tree.dagger_fix, Tree.bind_node]
  simp only [Tree.ret_bind, Sum.elim_inr]

private theorem loop_support (hv : supp v ⊆ D) : Supports (↑D : Set A) (allocLoop v) := by
  let a : (asig A).Act := ⟨SEOp.alloc, v⟩
  have ha : Supports (↑D : Set A) a := supports_iff_supp.mpr (by rwa [SSA.Std.supp_alloc])
  have hr : Supports (↑D : Set A) (Tree.ret (.inr ()) : Tree (asig A).R (PUnit ⊕ Unit)) :=
    fun π _ => Tree.smul_ret π _
  intro π hπ
  exact Tree.smul_dagger π (fun _ => Tree.supports_node_const ha hr π hπ) ()

theorem allocLoop_valid (hv : supp v ⊆ D) :
    ValidRuns (mach A) sem (fun _ => ∅) (fun _ => ∅) D (Tree.thrF (allocLoop v)) p := by
  have safe : (mach A).SafeDRev sem (fun _ => ∅) (fun _ => ∅) D (Tree.thrF (allocLoop v)) p := by
    let R : SafeRelD A (asig A) (Heap A) F PUnit :=
      fun _ _ K c _ => supp v ⊆ K ∧ c = Tree.thrF (allocLoop v)
    refine ⟨R, ⟨hv, rfl⟩, ?_⟩
    rintro Q Sp K _ h ⟨hk, rfl⟩
    have hs := Tree.thrF_supports (Fml := F) (loop_support hk)
    rw [unfold_loop, Tree.thrF_node] at hs ⊢
    apply Machine.safeDF_baseRev hs
    intro g w hj
    refine ⟨Option.some_ne_none _, ?_⟩
    rintro B x w' ⟨_, eq, mem, sub, dis⟩ fresh
    have apart : Disjoint B (supp (⟨SEOp.alloc, v⟩ : (asig A).Act)) := by
      rw [SSA.Std.supp_alloc]
      exact fresh.mono_right hk
    obtain ⟨h', joined⟩ := (SSA.Std.localAct_alloc v).frame (Option.some_ne_none _) hj eq mem sub apart dis
    exact ⟨h', joined, (hk.trans Finset.subset_union_left).trans Finset.subset_union_left, rfl⟩
  exact safe.validRuns (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)

variable {T : Tbl A (Heap A) F} {t : A} {o : Option F}
  {E : Pool.Env A (Heap A) F PUnit} {q : E.Q}

theorem allocLoop_step (hv : supp v ⊆ D)
    (fit : Fits sem (Cfg.one T t (Tree.thrF (allocLoop v)) p o) (E.part q)) :
    ∃ K h, D ⊂ K ∧
      (sys (mach A) sem E).step (D, Cfg.one T t (Tree.thrF (allocLoop v)) p o, q)
        (K, Cfg.one T t (Tree.thrF (allocLoop v)) (h, p.2) o, q) ∧
      Fits sem (Cfg.one T t (Tree.thrF (allocLoop v)) (h, p.2) o) (E.part q) := by
  let c := Tree.thrF (𝔸 := A) (Fml := F) (allocLoop v)
  obtain ⟨z, hz⟩ := fit
  have hit : (Cfg.one T t c p o).pool.val t = some
      (Tree.node ⟨.inl SEOp.alloc, v⟩ (fun _ => c), p) := by
    refine (FMap.val_single_self ..).trans ?_
    have eq : c = Tree.node ⟨.inl SEOp.alloc, v⟩ (fun _ => c) :=
      (congrArg Tree.thrF (unfold_loop v)).trans (Tree.thrF_node ..)
    exact congrArg (fun d => some (d, p)) eq
  have nf : ¬ ActionFault (mach A) D ⟨SEOp.alloc, v⟩ p.1 := by
    rw [actionFault_iff_of_pers (SSA.Std.localAct_alloc v).persAct (by rwa [SSA.Std.supp_alloc])]
    exact Option.some_ne_none _
  obtain ⟨O, eqO, choices⟩ := base_outcomes hz hit nf (supp z.1)
  obtain ⟨out, mem⟩ := step_nonempty _ eqO
  obtain ⟨B, x, w, h, fresh, _, ⟨_, eq, hx, sub, dis⟩, step, fit'⟩ := (choices out).mp mem
  have apart := fresh.mono_right Finset.subset_union_left
  obtain ⟨rfl, _, _, _⟩ := SSA.Std.alloc_mem eq hx sub (apart.mono_right hv) dis
  rw [Cfg.one_setThr'] at step fit'
  refine ⟨_, h, ?_, .mk hz step fresh, _, fit'⟩
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.subset_union_left.trans Finset.subset_union_left, ?_⟩
  intro same
  apply Finset.disjoint_singleton_left.mp apart
  rw [same]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
    (sub (Finset.mem_singleton_self _))))

theorem allocLoop_divAt (hv : supp v ⊆ D)
    (fit : Fits sem (Cfg.one T t (Tree.thrF (allocLoop v)) p o) (E.part q)) :
    DivAt (mach A) sem E D (Cfg.one T t (Tree.thrF (allocLoop v)) p o) q q := by
  refine ⟨_, _, .refl _, fun u => ∃ K r, u = (K, Cfg.one T t (Tree.thrF (allocLoop v)) r o, q) ∧
    supp v ⊆ K ∧ Fits sem u.2.1 (E.part q), ⟨_, _, rfl, hv, fit⟩, ?_⟩
  rintro _ ⟨K, r, rfl, hk, hf⟩
  obtain ⟨L, h, grow, step, fit'⟩ := allocLoop_step hk hf
  exact .inr ⟨_, step, _, _, rfl, hk.trans grow.subset, fit'⟩

theorem allocLoop_not_total (hv : supp v ⊆ D) :
    ¬ NoFault.RunTotal (mach A) sem Set.univ (fun _ => ∅) D (Tree.thrF (allocLoop v))
      (SepAlg.emp, SepAlg.emp) := by
  intro total
  let t : A := Classical.choice (inferInstance : Nonempty A)
  let E := (SSA.Env.triv A (Heap A)).pool F PUnit
  let q : (SSA.Env.triv A (Heap A)).Q := PUnit.unit
  have st : Start E (insert t D) Tbl.nil t (SepAlg.emp, SepAlg.emp) none q :=
    start_pool (SSA.Env.triv_named _) (Finset.mem_insert_self ..)
      (by rw [NomSepAlg.supp_emp]; exact Finset.empty_subset _) (fun _ h => nomatch h)
      (SSA.Env.triv_supports _ q)
  have hf : Fits sem (Cfg.one Tbl.nil t (Tree.thrF (allocLoop v)) (SepAlg.emp, SepAlg.emp) none) (E.part q) :=
    fits_pool _ (SSA.Env.triv_fits _ q)
  have sub := Finset.subset_insert t D
  exact (total E _ q t _ _ (Set.mem_univ _) sub st (stopOk_empty none) hf q).1
    (allocLoop_divAt (hv.trans sub) hf)

end SSA.Refinement.BaseProgress.Proofs
