module

public import Silmaril.SSA.ExecGhost.Choice.Defs

/-!
# Binary choice in Krishnaswami's machine

New proofs for *ssa-v2*, notes/concurrent/ghost.md, decision 45.
-/

public section

namespace SSA.ExecGhost.Proofs

open Nom SepAlg Machine
open scoped Pointwise

variable {𝔸 W X : Type} {S : ActSig} [DecidableEq 𝔸] [Infinite 𝔸]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] (M : Machine 𝔸 S W)
  {B : Finset 𝔸} {w w' : W} {x : X}

theorem choice_equivariant {M : Machine 𝔸 S W} (hM : M.Equivariant) :
    (choiceMachine M).Equivariant := by
  rintro π ⟨k, v⟩ w
  cases k with
  | inl k => exact hM π ⟨k, v⟩ w
  | inr u =>
    change some (Set.range fun b : Bit => Res.mk ∅ (b, π • w)) =
      some ((fun o : Res 𝔸 (Bit × W) => π • o) '' (Set.range fun b : Bit => Res.mk ∅ (b, w)))
    rw [← Set.range_comp]
    congr 2
    funext b
    simp only [Function.comp_apply, Res.smul_mk, Finset.map_empty]
    cases b <;> rfl

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem flip_step (b : Bit) :
    (choiceMachine M).ActStep (flip S) w B b w' ↔ B = ∅ ∧ w' = w := by
  constructor
  · rintro ⟨_, he, hm, hsub, _⟩
    cases Option.some.inj he
    obtain ⟨c, hc⟩ := hm
    obtain ⟨hp, hd⟩ := Res.eq_of_mk_eq_mk_empty hc.symm
    exact ⟨Finset.eq_empty_iff_forall_notMem.mpr
      (fun _ hi => Finset.disjoint_left.mp hd hi (hsub hi)), congrArg Prod.snd hp⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, rfl, ⟨b, rfl⟩, Finset.empty_subset _, Finset.disjoint_empty_left _⟩

theorem flip_exits (b : Bit) :
    (choiceMachine M).Exits (Tree.op (flip S)) w ∅ b w := by
  exact exits_op_iff.mpr ⟨_, rfl, ⟨b, rfl⟩, Finset.empty_subset _,
    Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩

/-- The two results remain distinct even modulo renaming of private names. -/
theorem flip_not_oneOut (w : W) : ¬ (choiceMachine M).OneOut (Tree.op (flip S)) w := by
  let H := fun b : Bit => (show (choiceMachine M).ExitsTo (Tree.op (flip S)) w
    (Res.mk ∅ (b, w)) from exitsTo_op_iff.mpr ⟨_, rfl, ⟨b, rfl⟩⟩)
  rintro ⟨_, ⟨_, hn⟩ | ⟨_, _, _, hu⟩⟩
  · exact hn _ (H (.inl ()))
  · have he := (hu _ (H (.inl ()))).trans (hu _ (H (.inr ()))).symm
    exact Sum.inl_ne_inr (congrArg Prod.fst (Res.eq_of_mk_eq_mk_empty he).1)

/-- This is the concurrent segment predicate used by the standard effect model. -/
theorem flip_not_psiRo (hM : M.Equivariant) (D : Finset 𝔸) (h : W) :
    ¬ (choiceMachine M).psiRo Bit D (Tree.op (flip S)) h := by
  intro hr
  have hE := choice_equivariant hM
  rcases (hr _ _ (join_emp h)).2 with hbot | ⟨_, hret⟩
  · exact hbot.not_exits hE (flip_exits M (.inl ()))
  · have hl := (hret.exits_ret hE (flip_exits M (.inl ()))).1
    have hh := (hret.exits_ret hE (flip_exits M (.inr ()))).1
    exact Sum.inl_ne_inr (hl.trans hh.symm)

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem bit_fixed (π : FinPerm 𝔸) (b : Bit) : π • b = b := by
  cases b <;> rfl

omit [Infinite 𝔸] in
private theorem supported_flip {κ : (withFlip S).R (flip S) → Tree (withFlip S).R X}
    (h : ∀ b, Avoids (∅ : Finset 𝔸) (κ b)) :
    Avoids (∅ : Finset 𝔸) (Tree.node (R := (withFlip S).R) (flip S) κ) := by
  obtain ⟨l, hl, _⟩ := h (.inl ())
  obtain ⟨r, hr, _⟩ := h (.inr ())
  refine ⟨l ∪ r, ?_, Finset.disjoint_empty_left _⟩
  intro π hπ
  rw [Tree.smul_node]
  change Tree.node (R := (withFlip S).R) (flip S) (fun b : Bit => π • κ (π⁻¹ • b)) = _
  apply congrArg
  funext b
  rw [bit_fixed]
  cases b with
  | inl _ => exact hl π (fun a ha => hπ a (Finset.mem_union_left _ ha))
  | inr _ => exact hr π (fun a ha => hπ a (Finset.mem_union_right _ ha))

private theorem supported_ret (z : X) :
    Avoids (∅ : Finset 𝔸) (Tree.ret z : Tree (withFlip S).R X) := by
  exact ⟨supp z, fun π hp => by rw [Tree.smul_ret, supp_supports z π hp],
    Finset.disjoint_empty_left _⟩

theorem exits_flip_node {κ : (withFlip S).R (flip S) → Tree (withFlip S).R X}
    (h : ∀ b, Avoids (∅ : Finset 𝔸) (κ b)) :
    (choiceMachine M).Exits (Tree.node (R := (withFlip S).R) (flip S) κ) w B x w' ↔
      ∃ b, (choiceMachine M).Exits (κ b) w B x w' := by
  rw [exits_node_iff]
  constructor
  · rintro ⟨_, b, _, _, hs, _, hx, rfl⟩
    obtain ⟨rfl, rfl⟩ := (flip_step M b).mp hs
    exact ⟨b, by simpa using hx⟩
  · rintro ⟨b, hb⟩
    exact ⟨∅, b, w, B, (flip_step M b).mpr ⟨rfl, rfl⟩, supported_flip h, hb, by simp⟩

/-- Two independent calls can disagree. Copying the value of one call cannot. -/
theorem duplicate_counterexample (w : W) :
    (choiceMachine M).Exits (twice S) w ∅ (.inl (), .inr ()) w ∧
      ¬ (choiceMachine M).Exits (shared S) w ∅ (.inl (), .inr ()) w := by
  constructor
  · refine (exits_flip_node M (fun _ => supported_flip (fun _ => supported_ret _))).mpr ?_
    refine ⟨.inl (), (exits_flip_node M (fun _ => supported_ret _)).mpr ?_⟩
    exact ⟨.inr (), .ret _ _⟩
  · intro hx
    obtain ⟨b, hb⟩ := (exits_flip_node M (fun _ => supported_ret _)).mp hx
    have he := ((choiceMachine M).exits_ret_iff.mp hb).2.1
    exact Sum.inl_ne_inr ((congrArg Prod.fst he).trans (congrArg Prod.snd he).symm)

private theorem halts_flip_node {κ : (withFlip S).R (flip S) → Tree (withFlip S).R X}
    (h : ∀ b, Avoids (∅ : Finset 𝔸) (κ b)) {P : (withFlip S).Act → W → Prop}
    (hp : ¬ P (flip S) w) :
    (choiceMachine M).Halts P (Tree.node (flip S) κ) w ↔
      ∃ b, (choiceMachine M).Halts P (κ b) w := by
  rw [halts_node_iff, or_iff_right hp]
  constructor
  · rintro ⟨_, b, _, hs, _, hx⟩
    obtain ⟨_, rfl⟩ := (flip_step M b).mp hs
    exact ⟨b, hx⟩
  · rintro ⟨b, hb⟩
    exact ⟨∅, b, w, (flip_step M b).mpr ⟨rfl, rfl⟩, supported_flip h, hb⟩

theorem shows_flip_node {κ : (withFlip S).R (flip S) → Tree (withFlip S).R X}
    (h : ∀ b, Avoids (∅ : Finset 𝔸) (κ b)) (o : Outcome 𝔸 W X) :
    shows (choiceMachine M) (Tree.node (flip S) κ) w o ↔
      ∃ b, shows (choiceMachine M) (κ b) w o := by
  cases o with
  | exit => exact exits_flip_node M h
  | fault =>
    exact halts_flip_node M h (P := fun a v => (choiceMachine M).step a v = none) (by intro hf; cases hf)
  | block =>
    refine halts_flip_node M h (P := fun a v => (choiceMachine M).step a v = some ∅) ?_
    intro he
    have hx := (flip_step M (.inl ()) (w := w) (w' := w) (B := ∅)).mpr ⟨rfl, rfl⟩
    obtain ⟨_, ho, hm, _⟩ := hx
    rw [Option.some.inj (ho.symm.trans he)] at hm
    exact hm
  | diverge =>
    simp only [shows, diverges_node_iff]
    constructor
    · rintro ⟨_, b, _, hs, _, hx⟩
      obtain ⟨_, rfl⟩ := (flip_step M b).mp hs
      exact ⟨b, hx⟩
    · rintro ⟨b, hb⟩
      exact ⟨∅, b, w, (flip_step M b).mpr ⟨rfl, rfl⟩, supported_flip h, hb⟩

variable {l r t : Tree (withFlip S).R X}

omit [Infinite 𝔸] in
theorem supported_choose (hl : Avoids (∅ : Finset 𝔸) l) (hr : Avoids (∅ : Finset 𝔸) r) :
    Avoids (∅ : Finset 𝔸) (choose l r) := by
  apply supported_flip
  intro b
  cases b <;> assumption

theorem shows_choose (hl : Avoids (∅ : Finset 𝔸) l) (hr : Avoids (∅ : Finset 𝔸) r)
    (o : Outcome 𝔸 W X) : shows (choiceMachine M) (choose l r) w o ↔
      shows (choiceMachine M) l w o ∨ shows (choiceMachine M) r w o := by
  let κ : (withFlip S).R (flip S) → Tree (withFlip S).R X :=
    Sum.elim (fun _ => l) (fun _ => r)
  have hs : ∀ b, Avoids (∅ : Finset 𝔸) (κ b) := by intro b; cases b <;> assumption
  refine (shows_flip_node M hs o).trans ?_
  constructor
  · rintro ⟨b, hb⟩
    cases b with
    | inl _ => exact Or.inl hb
    | inr _ => exact Or.inr hb
  · rintro (h | h)
    · exact ⟨.inl (), h⟩
    · exact ⟨.inr (), h⟩

end SSA.ExecGhost.Proofs
