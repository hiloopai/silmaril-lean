module

public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Record
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Specs.Thms

/-! On Neel Krishnaswami's designated heap a stable step either writes
its addressed cell or leaves the heap unchanged. -/

public section
namespace SSA.LoopConversion.SilentTransfer.Proofs

open Nom SepAlg Machine Designated.SC.Std
open scoped ProdAlg
noncomputable section

variable {A : Type} [DecidableEq A] [Infinite A] {w v : Heap A} {a : (model A).sig.Act} {b : (model A).sig.R a}

theorem emptyOp : (model A).Mt.ActStep a w ∅ b v ↔ (model A).Mt.Step (Tree.op a) w ∅ (Tree.ret b) v := by
  rw [step_op_iff]
  constructor
  · rintro ⟨O, eq, mem, sub, dis⟩
    exact ⟨O, b, eq, mem, sub, by simp, dis, rfl⟩
  rintro ⟨O, z, eq, mem, sub, _, dis, e⟩
  obtain rfl := Tree.ret_inj e
  exact ⟨O, eq, mem, sub, dis⟩

theorem read_stable (l : A) : StableAct (model A).Mt (readA l) := by
  refine ⟨Designated.Ref.Model.mt_localAct Std.localActD16 Heap.w1 _, ?_⟩
  intro w O B b v st mem sub
  have eq := (mt_step (𝔸 := A) Std.SEOpD16.read l w).trans (Std.step_readD16 l w)
  rw [eq] at st
  cases ev : w.val l with
  | none => rw [ev, Option.map_none] at st; cases st
  | some x =>
    rw [ev, Option.map_some] at st
    obtain rfl := Option.some.inj st.symm
    obtain ⟨e, names⟩ := res_eq_empty (Set.mem_singleton_iff.mp mem) sub
    obtain ⟨_, rfl⟩ := Prod.mk.inj e
    exact ⟨names, fun _ h => h⟩

theorem own_write {l : A} (atLoc : writeLoc a = some l) (ok : (model A).Mt.step a w ≠ none) :
    ∃ x, w.val l = some x := by
  obtain ⟨f|g, arg⟩ := a
  · cases f <;> try {cases atLoc}
    obtain ⟨x, y⟩ := arg
    obtain rfl := Option.some.inj atLoc
    have own : x ∈ w.dom := by
      by_contra absent
      exact ok ((mt_step (𝔸 := A) Std.SEOpD16.write (x, y) w).trans
        ((Std.step_writeD16 x y w).trans (ite_eq_right absent)))
    exact Option.ne_none_iff_exists'.mp ((w.hdom _).mp own)
  · cases atLoc

theorem effect (stable : StableAct (model A).Mt a) (st : (model A).Mt.ActStep a w ∅ b v) :
    match writeLoc a with
    | none => v = w
    | some l => ∃ y, v = w.set l y := by
  have one := emptyOp.mp st
  obtain ⟨f|g, arg⟩ := a
  · cases f with
    | read => exact (step_read_iff.mp one).2.2
    | write => exact ⟨_, (step_write_iff.mp one).2.2⟩
    | alloc => exact (Finset.singleton_ne_empty _ (step_alloc_iff.mp one).1.symm).elim
    | free =>
      obtain ⟨mem, _, rfl⟩ := step_free_iff.mp one
      change A at arg
      let cell := Heap.single arg (.num 0)
      have fit : ∃ h, Join (w.erase arg) cell h :=
        ⟨_, Heap.join_iff.mpr ⟨by simp [cell, Heap.single_dom], rfl⟩⟩
      obtain ⟨O, eq, hit, sub, _⟩ := st
      obtain ⟨_, j⟩ := (stable.preserves eq hit sub).2 cell fit
      exact (Finset.disjoint_left.mp j.1 mem (by simp [cell, Heap.single_dom])).elim
    | flip =>
      obtain ⟨O, eq, hit, sub, _⟩ := st
      have same := (mt_step (𝔸 := A) Std.SEOpD16.flip PUnit.unit w).symm.trans eq
      rw [Std.step_flip] at same
      rw [← Option.some.inj same] at hit
      rcases hit with h|h <;> exact (Prod.mk.inj (Res.eq_of_mk_eq_mk_empty h).1).2
  · exact ((Designated.Ref.Model.mt_stutters (model A) Heap.w1).same (.inr g) arg w ∅ b v trivial st).1

end
end SSA.LoopConversion.SilentTransfer.Proofs
