module

import Silmaril.SSA.RunEffects.DetSeq.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlongSteps.Thms

/-!
Apply Silmaril's proof of Neel Krishnaswami's DetSeq on the standard heap.
Both allocations below return unit. Each address survives in the heap.
-/

namespace SSA.RunEffects.DetSeq.Client

open Nom Pool Designated Designated.Ref Designated.SC.Std
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

private def discard : A → Tree (model A).sig.R PUnit := fun _ => Tree.ret .unit

private noncomputable def allocate (v : Val A) : Tree (model A).sig.R PUnit :=
  (Tree.op (allocA v)).bind (discard (A := A))

private theorem discard_supported (D : Finset A) : FunSupports (↑D : Set A) (discard (A := A)) :=
  fun π _ _ => Tree.smul_ret π _

-- The *last* reply does not mention even one of the fresh heap addresses.
private theorem hidden (D : Finset A) (w : Heap A) (v : Val A) (hv : supp v ⊆ D) :
    ∃ x ∉ D, (model A).Mt.Exits (allocate v) w {x} PUnit.unit (w.set x v) ∧
      x ∈ supp (w.set x v) ∧ x ∉ supp (𝔸 := A) PUnit.unit ∧
      (model A).Mt.Det (Tree.op (allocA v)) {w} := by
  obtain ⟨x, fresh⟩ := Infinite.exists_notMem_finset (D ∪ supp w)
  have hx : x ∉ D := fun h => fresh (Finset.mem_union_left _ h)
  have st := step_alloc_iff.mpr ⟨rfl, fun h => fresh (Finset.mem_union_right _ h), fun h => hx (hv h), rfl⟩
  have ex : (model A).Mt.Exits (Tree.op (allocA v)) w {x} x (w.set x v) := by
    simpa only [Finset.union_empty] using Machine.Exits.step st (.ret _ _)
  have seq := ex.bind (discard_supported D) (Finset.disjoint_singleton_left.mpr hx) (.ret PUnit.unit _)
  rw [Finset.union_empty] at seq
  refine ⟨x, hx, seq, Heap.dom_subset_supp _ (by simp), by simp [SSA.Std.supp_punit], ?_⟩
  obtain ⟨O, e, mem, sub, _, disj⟩ := Machine.exits_op_iff.mp ex
  rcases standard_replayable (D ∪ supp w) (allocA v) w {x} x (w.set x v)
      (by rw [supp_allocA]; exact hv.trans Finset.subset_union_left) Finset.subset_union_right
      (Finset.disjoint_singleton_left.mpr fresh) ⟨O, e, mem, sub, disj⟩ with skip | replay
  · exact (Finset.singleton_ne_empty x skip.1).elim
  · exact replay.1

private theorem base (D : Finset A) (v : Val A) (hv : supp v ⊆ D) (w : Heap A) :
    Supports (↑D : Set A) (allocate v) ∧ (model A).Mt.Det (allocate v) {w} := by
  obtain ⟨_, _, _, _, _, det⟩ := hidden D w v hv
  have ha : Supports (↑D : Set A) (Tree.op (allocA v)) := Tree.supports_op ((supp_supports (allocA v)).mono
    (Finset.coe_subset.mpr (by rw [supp_allocA]; exact hv)))
  have sup := Tree.supports_bind ha (discard_supported D)
  rw [Set.union_self] at sup
  have hm := Model.mt_persAct (I := model A) SSA.Std.localActD16 Heap.w1
  have h := Machine.psiDet_bind mt_equivariant mt_noInvent Heap.w1 hm ha (discard_supported D) det
    (fun K _ w _ => Machine.psiDet_ret (D := K) PUnit.unit w)
  exact ⟨sup, h⟩

private theorem allocation (D : Finset A) (v : Val A) (hv : supp v ⊆ D)
    (p : Part A (Heap A) (thr A).Fml) :
    ValidRuns (model A).Mt (thr A).sem (fun _ => Set.univ) (fun _ => ∅) D (allocate v).thrF p ∧
    Pool.DetR (model A).Mt (thr A).sem D (allocate v).thrF p := by
  obtain ⟨sup, h⟩ := base D v hv p.1
  have hm := Model.mt_persAct (I := model A) SSA.Std.localActD16 Heap.w1
  have ok := valid_base Heap.w1 hm (thr A).sem_smul (p := p) sup h
  exact ⟨ok, ∅, allocate v, by rwa [Finset.union_empty], h,
    by rw [Finset.union_empty]; exact .refl ok⟩

example (D : Finset A) (v : Val A) (hv : supp v ⊆ D)
    (p : Part A (Heap A) (thr A).Fml) (hp : supp p ⊆ D) :
    Pool.DetR (model A).Mt (thr A).sem D
      ((allocate v).thrF.bind fun _ => (allocate v).thrF) p := by
  obtain ⟨valid, det⟩ := allocation D v hv p
  have hd : FunSupports (↑D : Set A) (fun _ : PUnit => (allocate v).thrF (Fml := (thr A).Fml)) :=
    fun π fix _ => valid.sup π fix
  have both := ValidRuns.bind Heap.w1 (Model.mt_persAct SSA.Std.localActD16 Heap.w1)
    mt_equivariant mt_noInvent (thr A).sem_smul hd subset_rfl valid
    (fun K _ r h _ _ => (allocation K v (hv.trans h) r).1)
  exact standard hd subset_rfl hp valid det (fun K _ r h _ _ _ => (allocation K v (hv.trans h) r).2) both

-- Choose one cell before the continuation is given. Its determinacy
-- witness can depend on the chosen cell despite the unit reply.
example (D : Finset A) (v : Val A) (hv : supp v ⊆ D)
    (p : Part A (Heap A) (thr A).Fml) (hp : supp p ⊆ D) {Y : Type} [Nominal A Y] :
    ∃ x ∉ D, x ∈ supp (p.1.set x v) ∧ ∀ (d : PUnit → (thr A).Tr Y),
      FunSupports (↑D : Set A) d →
      Pool.DetR (model A).Mt (thr A).sem (insert x D) (d .unit) (p.1.set x v, p.2) →
      ValidRuns (model A).Mt (thr A).sem (fun _ => Set.univ) (fun _ => ∅) D ((allocate v).thrF.bind d) p →
      Pool.DetR (model A).Mt (thr A).sem D ((allocate v).thrF.bind d) p := by
  obtain ⟨x, fresh, ex, live, _⟩ := hidden D p.1 v hv
  refine ⟨x, fresh, live, ?_⟩
  intro d hd next both
  obtain ⟨sup, det⟩ := base D v hv p.1
  exact bind_of_fresh_exit Heap.w1 (Model.mt_persAct SSA.Std.localActD16 Heap.w1)
    mt_equivariant mt_noInvent (thr A).sem_smul mt_not_blocked standard_replayable
    sup det (.refl (allocation D v hv p).1) hd hp ex (Finset.disjoint_singleton_left.mpr fresh)
    next both

end SSA.RunEffects.DetSeq.Client
