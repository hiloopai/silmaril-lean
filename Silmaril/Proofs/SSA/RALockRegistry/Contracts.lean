module

public import Silmaril.SSA.RALockRegistry.Contracts.Defs

/-! Transfer Neel Krishnaswami's partial safety contracts through
dynamic registration in the standard pool. See NOTICES/KrishnaswamiSSA
and the topic guide. -/

public section

namespace SSA.RALockRegistry.Proofs

open Nom SepAlg RAModelBridge
open scoped Pointwise ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {root : A} {c : (Std.thr A).Tr X} {h g : Heap A} {m : Memory A} {D B : Finset A}
  {Q : Finset A → Set (X × Part A (Heap A) (Std.Fml A))}

private theorem part_names (hj : Join h g m.heap) (hd : insert root (supp m.heap) ⊆ D) :
    supp (h, (emp : Tok A (Std.Fml A))) ⊆ D := by
  rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
  rw [Heap.w1 _ _ _ hj] at hd
  exact (Finset.subset_union_left.trans (Finset.subset_insert _ _)).trans hd

/-- Generalize RAModelBridge.safeD_certified to an arbitrary initial
reservation and keep the original annotated pool for literal_run. -/
private theorem init (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m (.inl root) h)
    (hd : insert root (supp m.heap) ⊆ D)
    (hs : (Std.model A).Mt.SafeD (Std.thr A).sem Q (fun _ => ∅) D c (h, emp)) :
    let σ := Pool.Cfg.closed root c (h, emp)
    Certified root (startKnown c m D) ∧ Supports (↑D : Set A) σ ∧
      Pool.Rel (Std.model A).Mt (Std.thr A).sem root (g, emp) D (St.init (Tree.forget c)) m.heap σ := by
  intro σ
  have hr := hd (Finset.mem_insert_self _ _)
  have hp := part_names hj hd
  have hf := Pool.fitsAt_closed (sem := (Std.thr A).sem) (c := c) (t₀ := root)
    (show Join (h, emp) (g, emp) (m.heap, (emp : Tok A (Std.Fml A))) from ⟨hj, join_emp _⟩)
  have hrel := Pool.Rel.init hs hf (Finset.empty_subset _) hr
  have hc : Supports (↑D : Set A) σ := Pool.Cfg.supports_iff.mpr
    ⟨Pool.Tbl.supports_nil, FMap.supports_single hr (Pool.supports_pair hs.supports (Pool.supports_iff_supp.mpr hp)),
      FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π, FMap.supports_empty⟩
  refine ⟨⟨hw, σ, (g, emp), D, hrel, ?_, subset_rfl, hc, (Finset.subset_insert _ _).trans hd⟩, hc, hrel⟩
  intro i o hi
  cases i with
  | thr t =>
    obtain rfl := Option.some.inj hi
    by_cases ht : t = root
    · subst t
      rw [Pool.Cfg.part_thr_of (e := (c, (h, emp))) (FMap.val_single_self _ _)]
      exact hv
    · simp only [σ, Pool.Cfg.part, Pool.Cfg.closed, FMap.val_single_of_ne ht]
      exact fun _ hx => (Finset.notMem_empty _ hx).elim
  | ent | lock => exact fun _ hx => (Finset.notMem_empty _ hx).elim
  | _ => cases hi

/-- A supported knowledge-independent consequence of the local
post gives a framed nominal contract, as in Threads §4.2(b). -/
theorem supported_correct (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m (.inl root) h)
    (hd : insert root (supp m.heap) ⊆ D)
    (hs : (Std.model A).Mt.SafeD (Std.thr A).sem Q (fun _ => ∅) D c (h, emp))
    {T : Set (X × Part A (Heap A) (Std.Fml A))} {s : Finset A}
    (ht : Supports (↑s : Set A) T) (hQ : ∀ E, Q E ⊆ T) :
    Correct root (startKnown c m D) g (Machine.plus T) := by
  have hc := (init hw hj hv hd hs).1
  refine correct_of_triple hc (Set.mem_singleton h) hj ?_
  apply Machine.run_triple_safeT (tot := False) (sem := (Std.thr A).sem) (lvl := fun _ => 0)
    Std.mt_equivariant Heap.w1 ht
  rintro k rfl
  have hp := part_names hj hd
  rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty] at hp
  exact ⟨D, hp, (hs.safeT (fun he => he) (fun _ => 0) ⊤ ∅).conseq
    (fun _ E _ hz => ⟨hQ E hz, False.elim⟩) (fun _ _ => Set.Subset.rfl)⟩

/-- Names in the post need no support bound for certification or
freedom from reachable faults. -/
theorem closed_safe (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m (.inl root) h)
    (hd : insert root (supp m.heap) ⊆ D)
    (hs : (Std.model A).Mt.SafeD (Std.thr A).sem Q (fun _ => ∅) D c (h, emp)) :
    Certified root (startKnown c m D) ∧ ¬ Faults root (startKnown c m D) := by
  have ht := supported_correct hw hj hv hd hs (s := ∅) (T := Set.univ)
    (fun _ _ => Set.smul_set_univ) (fun _ => Set.subset_univ _)
  exact ⟨ht.certified, ht.safe⟩

/-- Threads §3 permits posts monotone in knowledge. Every RA exit from
a closed program has the very same names, main result and live heap
as a completed annotated pool run satisfying that post. -/
theorem closed_exit (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m (.inl root) h)
    (hd : insert root (supp m.heap) ⊆ D)
    (hs : (Std.model A).Mt.SafeD (Std.thr A).sem Q (fun _ => ∅) D c (h, emp)) (hQ : Monotone Q)
    {x : X} {d : Config A X} (he : Exits root (startKnown c m D) B x d) :
    d.known = D ∪ B ∧ Disjoint B D ∧ ∃ σ p,
      Pool.RunG (Std.model A).Mt (Std.thr A).sem (g, emp) D (Pool.Cfg.closed root c (h, emp)) B d.known σ ∧
      Pool.Rel (Std.model A).Mt (Std.thr A).sem root (g, emp) d.known d.pool d.mem.heap σ ∧
      σ.pool.dom = ∅ ∧ σ.out.val root = some (x, p) ∧ (x, p) ∈ Q d.known := by
  obtain ⟨hc, hσ, hr⟩ := init hw hj hv hd hs
  have hg := part_names (join_comm hj) hd
  have hG : Pool.GoodQ (Std.model A).Mt (Std.thr A).sem (fun _ => Q) D
      (Pool.Cfg.closed root c (h, emp)) (g, emp) := by
    refine ⟨hr.good.fits, ?_⟩
    intro a b p ht
    by_cases eq : a = root
    · subst a
      rw [Pool.Cfg.closed, FMap.val_single_self] at ht
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ht)
      exact hs.conseq (fun _ => Set.Subset.rfl) (fun _ => Set.empty_subset _)
    · simp [Pool.Cfg.closed, FMap.val_single_of_ne eq] at ht
  obtain ⟨σ, p, hs', hrest⟩ := literal_exit hc he hr hσ hg (fun _ => hQ) hG (fun _ _ ho => nomatch ho)
  exact ⟨(pool_names Std.mt_noInvent Heap.w1 hs' hσ hg).1, hs'.disjoint, σ, p, hs', hrest⟩

end SSA.RALockRegistry.Proofs
