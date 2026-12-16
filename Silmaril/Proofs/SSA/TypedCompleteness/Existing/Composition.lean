module

public import Silmaril.SSA.TypedCompleteness.Existing.Defs

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Existing.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality FootprintCompleteness
open Silmaril.SSA.AssertionCompleteness (realize fragment heapStraight)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
variable {X Y : Type} [Nominal N X] [Nominal N Y] {c : (model N).T X}
  {d : X → (model N).T Y} {w u : Heap N} {D : Finset N} {a : X} {b : Y}

private theorem av {B : Finset N} (h : (model N).M.Exits c w B a u) (e : B = ∅)
    (D : Finset N) : (model N).M.ExitsAv D c w B a u := by
  induction h generalizing D with
  | ret => exact .ret _ _ _
  | step st _ ih =>
    obtain ⟨rfl, rfl⟩ := Finset.union_eq_empty.mp e
    obtain ⟨_, h⟩ := st.stepN
    exact .step h (Finset.disjoint_empty_left _) (ih rfl _)

theorem split_bind (hc : Supports (↑D : Set N) c)
    (h : (model N).M.Exits (Tree.bind c d) w ∅ b u) :
    ∃ a v, (model N).M.Exits c w ∅ a v ∧ (model N).M.Exits (d a) v ∅ b u := by
  obtain ⟨_, x, v, _, hx, hy, e⟩ := (av h rfl D).of_bind hc (Finset.Subset.refl D)
  obtain ⟨rfl, rfl⟩ := Finset.union_eq_empty.mp e.symm
  exact ⟨x, v, hx, hy⟩

theorem whole (h : Replays c w D a u) : (model N).M.Exits c w ∅ a u := by
  obtain ⟨q, hx, hj⟩ := h w emp (join_emp w) (Finset.disjoint_empty_right D)
  rwa [join_func hj (join_emp q)]

@[expose] def Covered (n : ℕ) (c : (model N).T X) : Prop :=
  ∀ w, ¬ (model N).M.Faults c w → ∃ D a u, D.card ≤ n ∧ Replays c w D a u

theorem covered_ret (a : X) : Covered 0 (Tree.ret a : (model N).T X) :=
  fun w _ => ⟨∅, a, w, le_rfl, fun h _ hj _ => ⟨h, .ret _ _, hj⟩⟩

theorem covered_mono {m n : ℕ} (h : Covered m c) (hn : m ≤ n) : Covered n c := by
  intro w hw
  obtain ⟨D, a, u, hb, hh⟩ := h w hw
  exact ⟨D, a, u, hb.trans hn, hh⟩

private theorem cont_safe {B : Finset N} (h : (model N).M.Exits c w B a u)
    (hd : FunSupports (↑D : Set N) d) (hb : Disjoint B D)
    (hs : ¬ (model N).M.Faults (Tree.bind c d) w) : ¬ (model N).M.Faults (d a) u := by
  induction h with
  | ret => rwa [Tree.ret_bind] at hs
  | step st _ ih =>
    obtain ⟨hl, hr⟩ := Finset.disjoint_union_left.mp hb
    apply ih hr
    rintro ⟨_, _, _, _, hx, he, hf⟩
    exact hs ⟨_, _, _, _, .step (st.bind hd hl) hx, he, hf⟩

theorem covered_bind {m n : ℕ} (hc : Covered m c) (hd : FunSupports (↑D : Set N) d)
    (hk : ∀ x, Covered n (d x)) : Covered (n + m) (Tree.bind c d) := by
  intro w hs
  obtain ⟨A, x, v, hA, hx⟩ := hc w
    (Machine.not_faults_of_bind (Machine.withGhost_equivariant equivariant) hd hs)
  obtain ⟨B, y, u, hB, hy⟩ := hk x v (cont_safe (whole hx) hd (Finset.disjoint_empty_left _) hs)
  refine ⟨B ∪ A, y, u, (Finset.card_union_le _ _).trans (Nat.add_le_add hB hA), ?_⟩
  intro h g hj he
  obtain ⟨h₁, h₂⟩ := Finset.disjoint_union_left.mp he
  obtain ⟨v', hx', hj'⟩ := hx h g hj h₂
  obtain ⟨u', hy', hj''⟩ := hy v' g hj' h₁
  exact ⟨u', by simpa only [Finset.empty_union] using hx'.bind hd (Finset.disjoint_empty_left _) hy', hj''⟩

end SSA.TypedCompleteness.Existing.Proofs
