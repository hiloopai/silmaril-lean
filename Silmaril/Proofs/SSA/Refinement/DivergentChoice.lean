module

public import Silmaril.SSA.Refinement.DivergentChoice.Defs
import Silmaril.SSA.Krishnaswami9BA.Thread.SafeDChoice.Thms

/-! Outcomes and safety for the two-cell example in Neel Krishnaswami's SSA calculus. -/

public section

namespace SSA.Refinement.DivergentChoice.Proofs

open Designated.SC.Std Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {a b : A} {D : Finset A} {w : Heap A}

private theorem free_support (ha : a ∈ D) : Supports (↑D : Set A) (freeBot a) := by
  apply Tree.supports_node_const _ (fun π _ => Tree.smul_bot π)
  intro π hπ
  apply smul_eq_of_fixes_supp
  rw [supp_freeA]
  exact fun _ he => hπ _ (Finset.singleton_subset_iff.mpr ha he)

theorem supports (ha : a ∈ D) (hb : b ∈ D) : Supports (↑D : Set A) (eitherCell a b) :=
  (model A).flipS.supports_oplus (free_support ha) (free_support hb)

private theorem free_enabled (ha : a ∈ w.dom) :
    (model A).Mt.step (freeA a) w = some {Res.mk ∅ (PUnit.unit, w.erase a)} := by
  exact (mt_step .free a w).trans ((Std.step_freeD16 a w).trans (ite_eq_left ha))

private theorem free_step (ha : a ∈ w.dom) :
    (model A).Mt.Step (freeBot a) w ∅ ⊥ (w.erase a) :=
  Machine.Step.node_empty (free_support ha) (free_enabled ha) (Set.mem_singleton _)

private theorem either_node (a b : A) :
    eitherCell a b = Tree.node (model A).flipS.ch ((model A).flipS.pick (freeBot a) (freeBot b)) :=
  (Tree.node_eq_bind _ _).symm

private theorem choose_step (ha : a ∈ w.dom) (hb : b ∈ w.dom) :
    (model A).Mt.Step (eitherCell a b) w ∅ (freeBot a) w ∧
    (model A).Mt.Step (eitherCell a b) w ∅ (freeBot b) w := by
  have hs := supports ha hb
  rw [either_node] at hs ⊢
  have h := (model A).flipS.step_eq w
  have left := Machine.Step.node_empty hs h (b := (model A).flipS.l) (w' := w) (Or.inl rfl)
  have right := Machine.Step.node_empty hs h (b := (model A).flipS.r) (w' := w) (Or.inr rfl)
  rw [Machine.Sched.pick_l] at left
  rw [Machine.Sched.pick_r] at right
  exact ⟨left, right⟩

private theorem of_step {c : (model A).T PUnit} {v : Heap A} {B : Finset A}
    (st : (model A).Mt.Step (eitherCell a b) w B c v) :
    v = w ∧ (c = freeBot a ∨ c = freeBot b) := by
  rw [either_node] at st
  obtain ⟨O, x, he, hx, hB, _, hdis, rfl⟩ := st.node_inv
  have hop : (model A).Mt.Step (Tree.op (model A).flipS.ch) w B (Tree.ret x) v :=
    Machine.step_op_iff.mpr ⟨O, x, he, hx, hB, by rw [(model A).flipS.supp_ch]; simp, hdis, rfl⟩
  obtain ⟨_, e, h⟩ := (model A).flipS.of_step_op hop
  exact ⟨e, h.imp (fun h => by rw [h, Machine.Sched.pick_l]) (fun h => by rw [h, Machine.Sched.pick_r])⟩

private theorem free_never (ha : a ∈ w.dom) :
    ¬ (model A).Mt.Faults (freeBot a) w ∧ ∀ o, ¬ (model A).Mt.ExitsTo (freeBot a) w o := by
  constructor
  · intro hf
    rcases Machine.faults_node hf with hn | ⟨_, _, _, st, bad⟩
    · rw [free_enabled ha] at hn
      cases hn
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := st.node_inv
      exact (model A).Mt.not_faults_bot bad
  · rintro _ ⟨_, _, _, hx, _⟩
    obtain ⟨_, _, _, _, st, exit, _⟩ := Machine.exits_node hx
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := st.node_inv
    exact (model A).Mt.not_exits_bot exit

theorem outcomes (ha : a ∈ w.dom) (hb : b ∈ w.dom) :
    ¬ (model A).Mt.Faults (eitherCell a b) w ∧ (model A).Mt.Diverges (eitherCell a b) w ∧
      ∀ o, ¬ (model A).Mt.ExitsTo (eitherCell a b) w o := by
  refine ⟨?_, Machine.Diverges.step (choose_step ha hb).1
    (Machine.Diverges.step (free_step ha) (model A).Mt.diverges_bot), ?_⟩
  · intro hf
    rw [either_node] at hf
    rcases Machine.faults_node hf with hn | ⟨_, _, _, st, bad⟩
    · rw [(model A).flipS.step_eq] at hn
      cases hn
    · rw [← either_node] at st
      obtain ⟨rfl, h | h⟩ := of_step st
      · exact (free_never ha).1 (h ▸ bad)
      · exact (free_never hb).1 (h ▸ bad)
  · rintro _ ⟨_, _, _, hx, _⟩
    rw [either_node] at hx
    obtain ⟨_, _, _, _, st, exit, _⟩ := Machine.exits_node hx
    rw [← either_node] at st
    obtain ⟨rfl, h | h⟩ := of_step st
    · exact (free_never ha).2 _ ⟨_, _, _, h ▸ exit, rfl⟩
    · exact (free_never hb).2 _ ⟨_, _, _, h ▸ exit, rfl⟩

end SSA.Refinement.DivergentChoice.Proofs
