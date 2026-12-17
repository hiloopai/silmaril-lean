module

public import Silmaril.SSA.LoopConversion.Store.Defs

/-! Check footprint, locality, totality and unique outcome on the standard heap. -/

public section
namespace SSA.LoopConversion.Store.Proofs

open Nom SepAlg Machine Designated.SC.Std
open scoped ProdAlg

variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {l : A} {w r : Heap A} {v : Val A} {s : Finset A} {x z : X} {value : X → Val A} {next : X → Y ⊕ X}

theorem bridge : Bridge (model A).Mt (thr A).sem :=
  ⟨Heap.w1, mt_equivariant, mt_noInvent, (thr A).sem_smul,
    Designated.Ref.Model.mt_not_blocked not_blocked⟩

private theorem step :
    (model A).Mt.step (writeA l v) w =
      if l ∈ w.dom then some {Res.mk ∅ (PUnit.unit, w.set l v)} else none :=
  (mt_step Std.SEOpD16.write (l, v) w).trans (Std.step_writeD16 l v w)

theorem write_stable (l : A) (v : Val A) : StableAct (model A).Mt (writeA l v) := by
  refine ⟨Designated.Ref.Model.mt_localAct Std.localActD16 Heap.w1 _, ?_⟩
  intro w O B b w' st hb hs
  rw [step] at st
  by_cases hl : l ∈ w.dom
  · rw [ite_eq_left hl] at st
    obtain rfl := Option.some.inj st.symm
    obtain ⟨eq, names⟩ := res_eq_empty (Set.mem_singleton_iff.mp hb) hs
    have env := (Prod.mk.inj eq).2
    subst w'
    refine ⟨names, ?_⟩
    rintro g ⟨_, j⟩
    exact ⟨_, (show Disjoint (insert l w.dom) g.dom from j.1).mono_left
      (Finset.subset_insert _ _), rfl⟩
  · rw [ite_eq_right hl] at st
    cases st

theorem smul_write (π : FinPerm A) (l : A) (v : Val A) (x : X) :
    π • write l v x = write (π l) (π • v) (π • x) := by
  unfold write writeA
  refine (Tree.smul_node_mk (S := (model A).sig) π (.inl Std.SEOpD16.write) (l, v)
    (fun _ => Tree.ret x)).trans ?_
  simp only [Tree.smul_ret]
  rfl

private theorem write_known : Supports (↑({l} ∪ supp v ∪ supp x) : Set A) (write l v x) := by
  intro π hp
  rw [smul_write, hp l (by simp),
    supp_supports v π (fun a ha => hp a (by simp [ha])),
    supp_supports x π (fun a ha => hp a (by simp [ha]))]

theorem write_exit (hl : l ∈ w.dom) :
    (model A).Mt.Exits (write l v x) w ∅ z r ↔ z = x ∧ r = w.set l v := by
  unfold write
  rw [exits_node_ret (f := fun _ => x)]
  constructor
  · rintro ⟨b, ⟨O, st, hb, _, _⟩, _, eq⟩
    rw [step, ite_eq_left hl] at st
    obtain rfl := Option.some.inj st.symm
    exact ⟨eq, (Prod.mk.inj (Res.eq_of_mk_eq_mk_empty (Set.mem_singleton_iff.mp hb)).1).2⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨PUnit.unit, ⟨_, step.trans (ite_eq_left hl), Set.mem_singleton _, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩, ⟨_, write_known, Finset.disjoint_empty_left _⟩, rfl⟩

theorem write_confined (hl : l ∈ w.dom) : Confined (model A).Mt (write l v x) w := by
  refine ⟨Acts.node_intro (write_stable l v) (fun _ => Acts.ret _ _), ?_⟩
  unfold write
  rw [faults_node_ret (f := fun _ => x), step, ite_eq_left hl]
  exact Option.some_ne_none _

theorem write_ends : ¬ (model A).Mt.Diverges (write l v x) w :=
  not_diverges_node_ret (f := fun _ => x)

theorem write_one (hl : l ∈ w.dom) : (model A).Mt.OneOut (write l v x) w := by
  have hc := write_confined (v := v) (x := x) hl
  refine ⟨hc.2, .inr ⟨Res.mk ∅ (x, w.set l v),
    ⟨∅, x, w.set l v, (write_exit hl).mpr ⟨rfl, rfl⟩, rfl⟩, write_ends, ?_⟩⟩
  rintro _ ⟨B, z, r, e, rfl⟩
  obtain rfl := noNames hc.1 e
  obtain ⟨rfl, rfl⟩ := (write_exit hl).mp e
  rfl

end SSA.LoopConversion.Store.Proofs
