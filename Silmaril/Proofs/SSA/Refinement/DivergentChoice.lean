module

public import Silmaril.SSA.Refinement.DivergentChoice.Defs
import Silmaril.SSA.Krishnaswami9BA.Thread.SafeDChoice.Thms

/-! Outcomes and safety for the two-cell example in Neel Krishnaswami's SSA calculus. -/

public section

namespace SSA.Refinement.DivergentChoice.Proofs

open Designated.SC.Std Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {a b : A} {D : Finset A} {w : Heap A}

private theorem prefix_support {c : (model A).T PUnit} (ha : a ∈ D)
    (hc : Supports (↑D : Set A) c) : Supports (↑D : Set A) (Tree.node (freeA a) fun _ => c) := by
  apply Tree.supports_node_const _ hc
  intro π hπ
  apply smul_eq_of_fixes_supp
  rw [supp_freeA]
  exact fun _ he => hπ _ (Finset.singleton_subset_iff.mpr ha he)

private theorem free_support (ha : a ∈ D) : Supports (↑D : Set A) (freeBot a) :=
  prefix_support ha (fun π _ => Tree.smul_bot π)

theorem supports (ha : a ∈ D) (hb : b ∈ D) : Supports (↑D : Set A) (eitherCell a b) :=
  (model A).flipS.supports_oplus (free_support ha) (free_support hb)

private theorem free_enabled (ha : a ∈ w.dom) :
    (model A).Mt.step (freeA a) w = some {Res.mk ∅ (PUnit.unit, w.erase a)} := by
  exact (mt_step .free a w).trans ((Std.step_freeD16 a w).trans (ite_eq_left ha))

theorem free_step (ha : a ∈ w.dom) :
    (model A).Mt.Step (freeBot a) w ∅ ⊥ (w.erase a) :=
  Machine.Step.node_empty (free_support ha) (free_enabled ha) (Set.mem_singleton _)

private theorem either_node (a b : A) :
    eitherCell a b = Tree.node (model A).flipS.ch ((model A).flipS.pick (freeBot a) (freeBot b)) :=
  (Tree.node_eq_bind _ _).symm

theorem choose_step (ha : a ∈ w.dom) (hb : b ∈ w.dom) :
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

theorem of_step {c : (model A).T PUnit} {v : Heap A} {B : Finset A}
    (st : (model A).Mt.Step (eitherCell a b) w B c v) :
    B = ∅ ∧ v = w ∧ (c = freeBot a ∨ c = freeBot b) := by
  rw [either_node] at st
  obtain ⟨O, x, he, hx, hB, _, hdis, rfl⟩ := st.node_inv
  have hop : (model A).Mt.Step (Tree.op (model A).flipS.ch) w B (Tree.ret x) v :=
    Machine.step_op_iff.mpr ⟨O, x, he, hx, hB, by rw [(model A).flipS.supp_ch]; simp, hdis, rfl⟩
  obtain ⟨hB, e, h⟩ := (model A).flipS.of_step_op hop
  exact ⟨hB, e, h.imp (fun h => by rw [h, Machine.Sched.pick_l]) (fun h => by rw [h, Machine.Sched.pick_r])⟩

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
      obtain ⟨_, rfl, h | h⟩ := of_step st
      · exact (free_never ha).1 (h ▸ bad)
      · exact (free_never hb).1 (h ▸ bad)
  · rintro _ ⟨_, _, _, hx, _⟩
    rw [either_node] at hx
    obtain ⟨_, _, _, _, st, exit, _⟩ := Machine.exits_node hx
    rw [← either_node] at st
    obtain ⟨_, rfl, h | h⟩ := of_step st
    · exact (free_never ha).2 _ ⟨_, _, _, h ▸ exit, rfl⟩
    · exact (free_never hb).2 _ ⟨_, _, _, h ▸ exit, rfl⟩

theorem deterministic (ha : a ∈ w.dom) (hb : b ∈ w.dom) :
    (model A).Mt.psiDet PUnit D (eitherCell a b) w := by
  rintro _ rfl _ _ hj
  obtain ⟨safe, bot⟩ := outcomes (mem_dom_left hj ha) (mem_dom_left hj hb)
  exact ⟨safe, Or.inl bot⟩

theorem branches (ha : a ∈ w.dom) (hb : b ∈ w.dom) (hne : a ≠ b) :
    (model A).Mt.Step (eitherCell a b) w ∅ (freeBot a) w ∧
    (model A).Mt.Step (eitherCell a b) w ∅ (freeBot b) w ∧
    (model A).Mt.Step (freeBot a) w ∅ ⊥ (w.erase a) ∧
    (model A).Mt.Step (freeBot b) w ∅ ⊥ (w.erase b) ∧
    w.erase a ≠ w.erase b := by
  obtain ⟨left, right⟩ := choose_step ha hb
  refine ⟨left, right, free_step ha, free_step hb, ?_⟩
  intro e
  have h : a ∈ (w.erase b).dom := by simpa using And.intro hne ha
  rw [← e, Heap.erase_dom] at h
  exact (Finset.mem_erase.mp h).1 rfl

variable {F : Type} [Nominal A F] {sem : F → Set (Part A (Heap A) F)}
  {Q : Finset A → Set (PUnit × Part A (Heap A) F)}
  {Sp : Finset A → Set (Part A (Heap A) F)} {p : Part A (Heap A) F}

private theorem safe_free {c : (model A).T PUnit} (ha : a ∈ p.1.dom)
    (hs : Supports (↑D : Set A) (Tree.node (freeA a) fun _ => c))
    (hc : ∀ D', D ⊆ D' → (model A).Mt.SafeDRev sem Q Sp D'
      (Tree.thrF c) (p.1.erase a, p.2)) :
    (model A).Mt.SafeDRev sem Q Sp D
      (Tree.thrF (Tree.node (freeA a) fun _ => c)) p := by
  have ht := Tree.thrF_supports (Fml := F) hs
  rw [Tree.thrF_node] at ht ⊢
  apply Machine.safeD_baseRev ht
  intro g v hj
  have hv := mem_dom_left hj ha
  refine ⟨(free_enabled hv).trans_ne (Option.some_ne_none _), ?_⟩
  rintro B x v' ⟨O, he, hx, hB, _⟩ _
  obtain ⟨_, rfl⟩ := Std.free_memD16 hv ((mt_step .free a v).symm.trans he) hx hB
  exact ⟨_, Heap.join_erase hj ha, hc _ (Finset.subset_union_left.trans Finset.subset_union_left)⟩

private theorem safe_freeBot (ha : a ∈ p.1.dom) (hd : a ∈ D) :
    (model A).Mt.SafeDRev sem Q Sp D (Tree.thrF (freeBot a)) p :=
  safe_free ha (free_support hd) fun _ _ => by
    rw [Tree.thrF_bot]
    exact Machine.safeD_botRev _ _ _ _

omit [Nominal A F] in
private theorem either_lift (a b : A) : Tree.thrF (𝔸 := A) (Fml := F) (eitherCell a b) =
    Tree.bind (Tree.thrF (Tree.op (model A).flipS.ch))
      ((model A).flipS.pick (Tree.thrF (freeBot a)) (Tree.thrF (freeBot b))) := by
  rw [eitherCell, Machine.Sched.oplus, Tree.thrF_bind]
  congr 1
  funext x
  exact (model A).flipS.pick_map (fun c => Tree.thrF c) (freeBot a) (freeBot b) x

theorem safe (ha : a ∈ p.1.dom) (hb : b ∈ p.1.dom) (da : a ∈ D) (db : b ∈ D) :
    (model A).Mt.SafeDRev sem Q Sp D (Tree.thrF (eitherCell a b)) p := by
  rw [either_lift]
  have h := (model A).flipS.safeD_choice (sem := sem) (Q := fun _ => ∅) (Sp := fun _ => ∅)
    (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl) (safe_freeBot ha da) (safe_freeBot hb db)
  exact h.conseq (fun _ => Set.empty_subset _) (fun _ => Set.empty_subset _)

theorem valid (ha : a ∈ p.1.dom) (hb : b ∈ p.1.dom) (da : a ∈ D) (db : b ∈ D) :
    Pool.ValidRuns (model A).Mt sem Q Sp D (Tree.thrF (eitherCell a b)) p := by
  have h := safe (sem := sem) (Q := fun _ => ∅) (Sp := fun _ => ∅) ha hb da db
  exact (h.validRuns (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)).conseq
    (fun _ => Set.empty_subset _) (fun _ => Set.empty_subset _)

/-! ## Releasing both cells -/

theorem supports_both (ha : a ∈ D) (hb : b ∈ D) : Supports (↑D : Set A) (bothCells a b) :=
  prefix_support ha (free_support hb)

theorem safe_both (ha : a ∈ p.1.dom) (hb : b ∈ p.1.dom) (hne : a ≠ b) (da : a ∈ D) (db : b ∈ D) :
    (model A).Mt.SafeDRev sem Q Sp D (Tree.thrF (bothCells a b)) p :=
  safe_free ha (supports_both da db) fun _ hd =>
    safe_freeBot (by simpa using And.intro hne.symm hb) (hd db)

theorem both_step (ha : a ∈ w.dom) (hb : b ∈ w.dom) :
    (model A).Mt.Step (bothCells a b) w ∅ (freeBot b) (w.erase a) :=
  Machine.Step.node_empty (supports_both ha hb) (free_enabled ha) (Set.mem_singleton _)

theorem of_free {c d : (model A).T PUnit} {v : Heap A} {B : Finset A} (ha : a ∈ w.dom)
    (st : (model A).Mt.Step (Tree.node (freeA a) fun _ => c) w B d v) :
    B = ∅ ∧ d = c ∧ v = w.erase a := by
  obtain ⟨_, _, he, hx, hB, _, _, rfl⟩ := st.node_inv
  obtain ⟨e, rfl⟩ := Std.free_memD16 ha ((mt_step .free a w).symm.trans he) hx hB
  exact ⟨e, rfl, rfl⟩

theorem deterministic_both (ha : a ∈ w.dom) (hb : b ∈ w.dom) (hne : a ≠ b) :
    (model A).Mt.psiDet PUnit D (bothCells a b) w := by
  rintro _ rfl _ v hj
  have ha' := mem_dom_left hj ha
  have hb' := mem_dom_left hj hb
  have hr : b ∈ (v.erase a).dom := by simpa using And.intro hne.symm hb'
  refine ⟨?_, Or.inl ⟨Machine.Diverges.step (both_step ha' hb')
    (Machine.Diverges.step (free_step hr) (model A).Mt.diverges_bot), ?_⟩⟩
  · intro hf
    rcases Machine.faults_node hf with hn | ⟨_, _, _, st, bad⟩
    · rw [free_enabled ha'] at hn
      cases hn
    · obtain ⟨_, rfl, rfl⟩ := of_free ha' st
      exact (free_never hr).1 bad
  · rintro _ ⟨_, _, _, hx, _⟩
    obtain ⟨_, _, _, _, st, exit, _⟩ := Machine.exits_node hx
    obtain ⟨_, rfl, rfl⟩ := of_free ha' st
    exact (free_never hr).2 _ ⟨_, _, _, exit, rfl⟩

end SSA.Refinement.DivergentChoice.Proofs
