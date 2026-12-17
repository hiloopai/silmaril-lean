module

public import Silmaril.SSA.UniformTotal.Example.Defs
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EffOrderRules.Thms
public import Silmaril.SSA.UniformTotal.Restore.Thms
public import Silmaril.SSA.UniformTotal.Invariant.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlongSteps.Thms

/-! Independent Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §§3.4–4 at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.TotalBounds.Example.Proofs

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

variable {l : SSA.Std.sigD16.LTy} {Post : PostL T l} {x : (model ℕ).lab l}
  {D : Finset ℕ} {ℓ : ℕ}

/-- The fitting start is independent of the token and reservation. -/
theorem fits (o : Obs) :
    HasStart (model ℕ).sig ((model ℕ).lab l) T.sem D (holding ℓ o).1 := by
  exact held_start (thr_precise R)

theorem missing_level (o : Obs) :
    ¬ HeldInv T.lvl (holding ℓ o).1 ∅ := by
  intro hi
  have free := noHeld_cell_iff.mp hi.noHeld
  exact Bool.noConfusion free

theorem wf : WellFounded decrease := by
  constructor
  intro a
  refine Acc.intro _ fun b h => Acc.intro _ fun c g => ?_
  cases h.1.symm.trans g.2

/-- The ceiling-1 bound works at every reservation covering the holding. -/
theorem relock (hx : Supports (↑D : Set ℕ) (Tree.ret x : T.Tr ((model ℕ).lab l)))
    (hp : supp (holding ℓ before).1 ⊆ D) (post : holding ℓ after ∈ Post x) :
    Bounds Post D (Tree.ret x) (releaseN ℓ (acquireN ℓ (Tree.ret x))) (holding ℓ before) := by
  have key : ℓ ∈ D := by
    apply hp
    change ℓ ∈ supp (cell (Heap ℕ) ℓ (LCell.full true R))
    rw [supp_cell]
    exact Finset.mem_insert_self ..
  have low : Below (T.lvl R) 1 ((∅ : Finset ℕ).erase (T.lvl R)) := by
    change Below 0 1 ((∅ : Finset ℕ).erase 0)
    simp [Below]
  have total : SafePT Post D (releaseN ℓ (acquireN ℓ (Tree.ret x))) (holding ℓ before) 1 ∅ :=
    restore_total (R := R) rfl rfl key hx low ⟨post, fun e => nomatch e⟩
  have hv := (project total).conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl)
  refine ⟨restore_le Heap.w1 mt_equivariant T.sem_smul (R := R) rfl rfl
    (ValidRuns.ret hx (fun _ _ => trivial)) hv, fun m O ha => ?_⟩
  obtain ⟨rfl, rfl⟩ := Obs.allows_obs.mp ha
  exact total

theorem handler_total (o : Obs) : Lab (result o) handler (result o) := by
  intro γ e
  refine ⟨Tree.ret e, fun q hq D hs _ => ?_⟩
  have hv : LeRet (model ℕ).Mt T.sem D (Tree.ret e) (Tree.ret e) q.1 :=
    LeR.refl (ValidRuns.ret (Machine.supports_ret_of_supp (Finset.subset_union_right.trans hs))
      (fun _ _ => trivial))
  exact bound_return hv hq

theorem body_total (o : Obs) : Lab (roundPost o) body.wkG (entry o) := by
  rintro ⟨γ, n | n⟩ e
  · refine ⟨Tree.ret (.inl e), fun q hq D _ _ => ?_⟩
    obtain rfl : q = holding γ.2 o := hq
    exact bound_return (LeR.refl (ValidRuns.ret (by intro π _; rw [Tree.smul_ret]; rfl)
      (fun _ _ => trivial))) (Or.inl rfl)
  · refine ⟨releaseN γ.2 (acquireN γ.2 (Tree.ret (.inl e))), fun q hq D _ hp => ?_⟩
    obtain rfl : q = holding γ.2 before := hq
    exact relock (by intro π _; rw [Tree.smul_ret]; rfl) hp (Or.inr rfl)

/-- The subject performs exactly one round and passes its result to the handler. -/
theorem loop_den (γ : (model ℕ).env Γ) (e : (model ℕ).lab K) :
    loop.den γ e = Tree.ret e := by
  change Tree.bind (Tree.dagger (fun x => Tree.ret (Sum.inl x)) e) Tree.ret = Tree.ret e
  rw [Tree.dagger_fix, Tree.ret_bind, Sum.elim_inl, Tree.ret_bind]

/-- Both ghost slices admit their respective holding at the same hidden entry. -/
theorem admits (o : Obs) (γ : (model ℕ).env Γ) (e : (model ℕ).lab K) :
    holding γ.2 o ∈ (entry o).ex.at γ e ∧ holding γ.2 before ∈ (entry o).ex.at γ e := by
  exact ⟨⟨.inl (), rfl⟩, ⟨.inr (), rfl⟩⟩

/-- At one fixed reservation the intersection forces an exit lockset
satisfying both token tests. Even the ceilings can be identical. -/
theorem no_common {o : Obs} {m : WithTop ℕ} (allowed : o.Allows m ∅) (different : o ≠ before)
    (γ : (model ℕ).env Γ) (e : (model ℕ).lab K)
    (b : T.Tr ((model ℕ).lab K)) (D : Finset ℕ) :
    ¬ (LeRet (model ℕ).Mt T.sem D (loop.den γ e) b (holding γ.2 o).1 ∧
       SafeAtT (result o) γ D b (holding γ.2 o) m ∅ ∧
       SafeAtT (result o) γ D b (holding γ.2 before) 1 ∅) := by
  rw [loop_den]
  rintro ⟨le, lo, hi⟩
  have tot := meet lo hi
  have pair := tot.conseq (fun _ _ => subset_rfl) (fun _ _ => Set.inter_subset_left)
  obtain ⟨L, ⟨left, keep⟩, ⟨right, _⟩⟩ :=
    return_mem Heap.w1 (fits o) (LeR.refl le.valid) le pair
  change holding γ.2 (o.set L) = holding γ.2 o ∨ holding γ.2 (o.set L) = holding γ.2 after at left
  change holding γ.2 (before.set L) = holding γ.2 o ∨ holding γ.2 (before.set L) = holding γ.2 after at right
  have same : L = ∅ := by
    rcases allowed with rfl | rfl
    · exact keep rfl
    · rcases left with h | h
      · exact (Obs.obs.inj (congrArg Prod.snd h)).2
      · have eq : m = 1 := (Obs.obs.inj (congrArg Prod.snd h)).1
        exact (different (by rw [eq])).elim
  rw [same] at right
  rcases right with h | h
  · exact different (congrArg Prod.snd h).symm
  · simp [holding, before, after] at h

/-- The uniform total reading fails the semantic fixTotal step. -/
theorem not_loop {o : Obs} {m : WithTop ℕ} (allowed : o.Allows m ∅) (different : o ≠ before) :
    ¬ Lab (result o) loop (entry o).ex := by
  intro h
  let γ : (model ℕ).env Γ := ((), 0)
  let e : (model ℕ).lab K := ()
  obtain ⟨b, hb⟩ := h γ e
  let D : Finset ℕ := supp γ ∪ supp e ∪ supp (holding γ.2 o).1
  have lo := hb _ (admits o γ e).1 D Finset.subset_union_left Finset.subset_union_right
  have hi := hb _ (admits o γ e).2 D Finset.subset_union_left Finset.subset_union_right
  exact no_common allowed different γ e b D ⟨lo.1, lo.2 _ _ allowed, hi.2 _ _ (Obs.allows_self ..)⟩

/-- The same conclusion has a pointwise witness. -/
theorem loop_pointwise (o : Obs) (γ : (model ℕ).env Γ) (e : (model ℕ).lab K) :
    Pointwise (T := T) ((result o).at γ) (supp γ ∪ supp e) (loop.den γ e) ((entry o).ex.at γ e) := by
  rw [loop_den]
  rintro q ⟨n | n, h⟩
  · obtain rfl : q = holding γ.2 o := h
    exact ⟨Tree.ret e, fun D hs _ => bound_return (LeR.refl (ValidRuns.ret
      (Machine.supports_ret_of_supp (Finset.subset_union_right.trans hs))
      (fun _ _ => trivial))) (.inl rfl)⟩
  · obtain rfl : q = holding γ.2 before := h
    exact ⟨releaseN γ.2 (acquireN γ.2 (Tree.ret e)), fun D hs hp =>
      relock (Machine.supports_ret_of_supp (Finset.subset_union_right.trans hs)) hp (.inr rfl)⟩

/-- O2 uses only the high slice. The receiver is a return on every part. -/
theorem done_total : Reg out done pre := by
  intro γ
  refine ⟨releaseN γ.2 (acquireN γ.2 (Tree.ret ())), fun q mem D _ hp => ?_⟩
  obtain rfl : q = holding γ.2 before := mem
  exact relock (by intro π _; rw [Tree.smul_ret]) hp rfl

theorem done_ro (γ : (model ℕ).env Γ) (p : Part ℕ (Heap ℕ) T.Fml) (D : Finset ℕ) :
    RoR (model ℕ).Mt T.sem D (done.den γ) p := by
  left
  exact ⟨(), LeR.refl (ValidRuns.ret (by intro π _; rw [Tree.smul_ret])
    (fun _ _ => trivial))⟩

theorem start_mem (γ : (model ℕ).env Γ) : holding γ.2 before ∈ start.sat γ := by
  let _ : SepAlg (LPart ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ
  exact ⟨_, emp, ⟨rfl, rfl⟩, rfl, join_emp _⟩

/-- The total-mode invariant and the output disagree on the obligation token. -/
theorem goal_empty (γ : (model ℕ).env Γ) (e : (model ℕ).lab K) : goal.at γ e = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨q, _, ⟨h, h'⟩, _, _⟩
  change q = holding γ.2 after at h
  change q = holding γ.2 before at h'
  simpa [holding, before, after] using h.symm.trans h'

/-- Even when the tree may depend on D, m and O there is no witness at this input. -/
theorem no_bound (γ : (model ℕ).env Γ) (D : Finset ℕ) (b : T.Tr ((model ℕ).lab K)) :
    ¬ (LeRet (model ℕ).Mt T.sem D (done.den γ) b (holding γ.2 before).1 ∧
       SafeAtT goal γ D b (holding γ.2 before) 1 ∅) := by
  rintro ⟨le, total⟩
  obtain ⟨L, mem, _⟩ := return_mem Heap.w1 (fits before) (LeR.refl le.valid) le total
  rw [goal_empty] at mem
  exact mem

theorem not_pointwise (γ : (model ℕ).env Γ) :
    ¬ Pointwise (T := T) (goal.at γ) (supp γ) (done.den γ) (start.sat γ) := by
  intro h
  obtain ⟨b, hb⟩ := h _ (start_mem γ)
  obtain ⟨le, tot⟩ := hb _ Finset.subset_union_left Finset.subset_union_right
  exact no_bound γ _ b ⟨le, tot 1 ∅ (Obs.allows_self ..)⟩

theorem not_done : ¬ Reg goal done start := by
  intro h
  obtain ⟨b, hb⟩ := h ((), 0)
  exact not_pointwise ((), 0) (fun q mem => ⟨b, hb q mem⟩)

/-- These are the full run effects of the subject terms, including
the predicate at every reached label. -/
theorem body_effect (o : Obs) : V4b3f8f5b.SC.CEffLabR (roundPost o) body.wkG (entry o) := by
  intro π γ e hp q _ D _ _
  apply V4b3f8f5b.SC.EffAtR.ret (L := roundPost o) (e := .inl e) _ hp
  exact supports_iff_supp.mp (fun _ _ => rfl)

theorem handler_effect (o : Obs) : V4b3f8f5b.SC.CEffLabR (result o) handler (result o) := by
  exact V4b3f8f5b.SC.CEffLabR.stoup (result o)

theorem done_effect : V4b3f8f5b.SC.CEffRegR out done pre Fx.one := by
  intro π hp γ q _ D _ _
  apply V4b3f8f5b.SC.EffAtR.ret (L := out) (e := ()) _ hp
  exact supports_iff_supp.mp (fun _ _ => rfl)

end
end SSA.Pool.TotalBounds.Example.Proofs
