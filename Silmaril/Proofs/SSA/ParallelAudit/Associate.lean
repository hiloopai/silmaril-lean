module

public import Silmaril.SSA.Krishnaswami.Par.SeqDiv.Thms
public import Silmaril.SSA.Krishnaswami.Par.Spawn.Thms
import Silmaril.SSA.Krishnaswami.Par.ChInter.Thms
import Silmaril.SSA.Krishnaswami.Par.ChSound.Thms

/-! New proof for **Neel Krishnaswami**'s *ssa-v2*, two-thread note §10.4.
Project any infinite run through one extra binary scheduler. Only that
scheduler's own choice can stutter. A choice inside a leaf counts as
a real step. The reverse construction inserts at most one extra step
before each real step in the grouped pair.
-/

public section

universe u

namespace SSA.Machine

open Nom SepAlg
open scoped Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

variable {D : Finset 𝔸} {a : Tree S.R X} {b : Tree S.R Y} {c : Tree S.R Z} {w : W}

namespace ParallelProofs

private abbrev TripleRel (𝔸 : Type u) (S : ActSig.{u}) (W X Y Z : Type u) :=
  Finset 𝔸 → Tree S.R X → Tree S.R Y → Tree S.R Z → W → Prop

private def More (M : Machine 𝔸 S W) (I : TripleRel 𝔸 S W X Y Z) : TripleRel 𝔸 S W X Y Z :=
  fun D a b c w => a = ⊥ ∨ b = ⊥ ∨ c = ⊥ ∨
    (∃ B a' b' w', M.PStep a b w B a' b' w' ∧ Disjoint B D ∧ I (D ∪ B) a' b' c w') ∨
    (∃ B c' w', M.Step c w B c' w' ∧ Disjoint B D ∧ I (D ∪ B) a b c' w')

private def Flat (M : Machine 𝔸 S W) : TripleRel 𝔸 S W X Y Z :=
  fun D a b c w => ∃ I, I D a b c w ∧ ∀ D a b c w, I D a b c w → More M I D a b c w

private theorem rotate (h : Flat M D a b c w) : Flat M D b c a w := by
  obtain ⟨I, hi, hm⟩ := h
  refine ⟨fun D b c a w => I D a b c w, hi, ?_⟩
  intro D b c a w h
  rcases hm D a b c w h with ha | hb | hc | ⟨_, _, _, _, step, dis, h'⟩ | ⟨_, _, _, step, dis, h'⟩
  · exact .inr (.inr (.inl ha))
  · exact .inl hb
  · exact .inr (.inl hc)
  · right; right; right
    cases step with
    | left hs => exact .inr ⟨_, _, _, hs, dis, h'⟩
    | right hs => exact .inl ⟨_, _, _, _, .left hs, dis, h'⟩
  · exact .inr (.inr (.inr (.inl ⟨_, _, _, _, .right step, dis, h'⟩)))

variable (s : M.Sched)

private def Inner : TripleRel 𝔸 S W X Y Z := fun D a b c w =>
  Known D a b w ∧ Supports (↑D : Set 𝔸) c ∧
    ∃ t, (t = s.inter a b ∨ t = s.interL a b ∨ t = s.interR a b) ∧ M.PDiv D t c w

private theorem peer (hI : M.NoInvent) (g : Known D a b w) (hc : Supports (↑D : Set 𝔸) c)
    {B : Finset 𝔸} {c' : Tree S.R Z} {w' : W} (h : M.Step c w B c' w') :
    Known (D ∪ B) a b w' ∧ Supports (↑(D ∪ B) : Set 𝔸) c' := by
  have h' := (show Known D a c w from ⟨g.s₁, hc, g.sw⟩).right hI h
  exact ⟨⟨h'.s₁, Known.sup_mono g.s₂ Finset.subset_union_left, h'.sw⟩, h'.s₂⟩

private theorem chosen (hI : M.NoInvent) (g : Known D a b w) (hc : Supports (↑D : Set 𝔸) c)
    {t : Tree S.R (X × Y)} (ht : t = s.interL a b ∨ t = s.interR a b)
    (hd : M.PDiv D t c w) : More M (Inner s) D a b c w := by
  rcases hd.unfold with e | e | ⟨B, t', c', w', hs, dis, hd'⟩
  · rcases ht with rfl | rfl
    · exact (Tree.side_eq_bot e).imp_right Or.inl
    · exact (Tree.side_eq_bot e).symm.imp_right Or.inl
  · exact .inr (.inr (.inl e))
  · right; right; right
    cases hs with
    | right hs =>
      obtain ⟨g', hc'⟩ := peer hI g hc hs
      exact .inr ⟨_, _, _, hs, dis, g', hc', _, .inr ht, hd'⟩
    | left hs =>
      left
      have hc' := Known.sup_mono hc (Finset.subset_union_left (s₂ := B))
      rcases ht with rfl | rfl
      · rcases s.step_interL_inv g.s₁ g.s₂ dis hs with ⟨_, h, rfl⟩ | ⟨_, _, rfl, h, rfl⟩
        · exact ⟨_, _, _, _, .left h, dis, g.left hI h, hc', _, .inl rfl, hd'⟩
        · exact ⟨_, _, _, _, .right h, dis, g.right hI h, hc', _, .inr (.inl rfl), hd'⟩
      · rcases s.step_interR_inv g.s₁ g.s₂ dis hs with ⟨_, h, rfl⟩ | ⟨_, _, rfl, h, rfl⟩
        · exact ⟨_, _, _, _, .right h, dis, g.right hI h, hc', _, .inl rfl, hd'⟩
        · exact ⟨_, _, _, _, .left h, dis, g.left hI h, hc', _, .inr (.inr rfl), hd'⟩

private theorem flatten (hI : M.NoInvent) (g : Known D a b w) (hc : Supports (↑D : Set 𝔸) c)
    (hd : M.PDiv D (s.inter a b) c w) : Flat M D a b c w := by
  refine ⟨Inner s, ⟨g, hc, _, .inl rfl, hd⟩, ?_⟩
  rintro D a b c w ⟨g, hc, t, ht, hd⟩
  rcases s.form_norm ht with ⟨rfl, ha, hb⟩ | h
  · rcases hd.unfold with e | e | ⟨B, t', c', w', hs, dis, hd'⟩
    · rw [s.inter_eq ha hb] at e
      exact (Tree.bot_ne_node _ _ e.symm).elim
    · exact .inr (.inr (.inl e))
    · cases hs with
      | left hs =>
        obtain ⟨rfl, rfl, ht⟩ := s.step_inv ha hb hs
        rw [Finset.union_empty] at hd'
        exact chosen s hI g hc ht hd'
      | right hs =>
        obtain ⟨g', hc'⟩ := peer hI g hc hs
        right; right; right; right
        exact ⟨_, _, _, hs, dis, g', hc', _, .inl rfl, hd'⟩
  · exact chosen s hI g hc h hd

private theorem group (hI : M.NoInvent) (g : Known D a b w) (hc : Supports (↑D : Set 𝔸) c)
    (hd : Flat M D a b c w) : M.PDiv D (s.inter a b) c w := by
  obtain ⟨I, hi, hm⟩ := hd
  let J := fun D t c w =>
    ∃ a b, I D a b c w ∧ Known D a b w ∧ Supports (↑D : Set 𝔸) c ∧ t = s.inter a b
  refine ⟨fun D t c w => t = ⊥ ∨ J D t c w ∨
    ∃ B t' w', M.Step t w B t' w' ∧ Disjoint B D ∧ J (D ∪ B) t' c w',
    .inr (.inl ⟨a, b, hi, g, hc, rfl⟩), ?_⟩
  rintro D t c w (rfl | ⟨a, b, hi, g, hc, rfl⟩ | ⟨B, t', w', st, dis, h⟩)
  · exact .inl rfl
  · rcases hm _ _ _ _ _ hi with rfl | rfl | rfl | ⟨B, _, _, _, st, dis, h⟩ | ⟨_, _, _, st, dis, h⟩
    · by_cases hb : ∃ y, b = Tree.ret y
      · obtain ⟨y, rfl⟩ := hb
        left
        rw [s.inter_ret_right, Tree.bot_bind]
      · right; right
        exact ⟨∅, _, _, w, .left (s.step_left Tree.bot_ne_ret (fun y e => hb ⟨y, e⟩) (g.inter s) w),
          Finset.disjoint_empty_left _, .inl (Tree.side_bot _ _ _)⟩
    · by_cases ha : ∃ x, a = Tree.ret x
      · obtain ⟨x, rfl⟩ := ha
        left
        rw [s.inter_ret_left, Tree.bot_bind]
      · right; right
        exact ⟨∅, _, _, w, .left (s.step_right (fun x e => ha ⟨x, e⟩) Tree.bot_ne_ret (g.inter s) w),
          Finset.disjoint_empty_left _, .inl (Tree.side_bot _ _ _)⟩
    · exact .inr (.inl rfl)
    · right; right
      have hc' := Known.sup_mono hc (Finset.subset_union_left (s₂ := B))
      cases st with
      | left hs =>
        by_cases hb : ∃ y, b = Tree.ret y
        · obtain ⟨y, rfl⟩ := hb
          exact ⟨_, _, _, _, .left (s.step_ret_right g hs dis), dis,
            .inr (.inl ⟨_, _, h, g.left hI hs, hc', rfl⟩)⟩
        · have ha : ∀ x, a ≠ Tree.ret x := fun _ e => M.not_step_ret (e ▸ hs)
          refine ⟨∅, _, _, w, .left (s.step_left ha (fun y e => hb ⟨y, e⟩) (g.inter s) w),
            Finset.disjoint_empty_left _, ?_⟩
          rw [Finset.union_empty]
          right; right
          exact ⟨_, _, _, s.step_interL hs (g.interL s) dis, dis, _, _, h, g.left hI hs, hc', rfl⟩
      | right hs =>
        by_cases ha : ∃ x, a = Tree.ret x
        · obtain ⟨x, rfl⟩ := ha
          exact ⟨_, _, _, _, .left (s.step_ret_left g hs dis), dis,
            .inr (.inl ⟨_, _, h, g.right hI hs, hc', rfl⟩)⟩
        · have hb : ∀ y, b ≠ Tree.ret y := fun _ e => M.not_step_ret (e ▸ hs)
          refine ⟨∅, _, _, w, .left (s.step_right (fun x e => ha ⟨x, e⟩) hb (g.inter s) w),
            Finset.disjoint_empty_left _, ?_⟩
          rw [Finset.union_empty]
          right; right
          exact ⟨_, _, _, s.step_interR hs (g.interR s) dis, dis, _, _, h, g.right hI hs, hc', rfl⟩
    · obtain ⟨g', hc'⟩ := peer hI g hc st
      exact .inr (.inr ⟨_, _, _, _, .right st, dis, .inr (.inl ⟨_, _, h, g', hc', rfl⟩)⟩)
  · exact .inr (.inr ⟨_, _, _, _, .left st, dis, .inr (.inl h)⟩)

theorem divD_inter_assoc (hI : M.NoInvent) (g : Known D a b w) (hc : Supports (↑D : Set 𝔸) c) :
    M.DivD D (s.inter (s.inter a b) c) w ↔ M.DivD D (s.inter a (s.inter b c)) w := by
  have h : Known D b c w := ⟨g.s₂, hc, g.sw⟩
  rw [s.divD_inter_iff hI ⟨g.inter s, hc, g.sw⟩, s.divD_inter_iff hI ⟨g.s₁, h.inter s, g.sw⟩]
  exact ⟨fun hd => (group s hI h g.s₁ (rotate (flatten s hI g hc hd))).swap,
    fun hd => group s hI g hc (rotate (rotate (flatten s hI h g.s₁ hd.swap)))⟩

theorem diverges_inter_assoc (hE : M.Equivariant) (hI : M.NoInvent)
    (g : Known D a b w) (hc : Supports (↑D : Set 𝔸) c) :
    M.Diverges (s.inter (s.inter a b) c) w ↔ M.Diverges (s.inter a (s.inter b c)) w := by
  have h : Known D b c w := ⟨g.s₂, hc, g.sw⟩
  have hl : Known D (s.inter a b) c w := ⟨g.inter s, hc, g.sw⟩
  have hr : Known D a (s.inter b c) w := ⟨g.s₁, h.inter s, g.sw⟩
  have e := divD_inter_assoc s hI g hc
  exact ⟨fun hd => (e.mp (hd.divD hE hI (hl.inter s) D)).diverges,
    fun hd => (e.mpr (hd.divD hE hI (hr.inter s) D)).diverges⟩

theorem exitsTo_inter_assoc (hE : M.Equivariant) (g : Known D a b w) (hc : Supports (↑D : Set 𝔸) c)
    (B : Finset 𝔸) (x : X) (y : Y) (z : Z) (v : W) :
    M.ExitsTo (s.inter (s.inter a b) c) w (Res.mk B (((x, y), z), v)) ↔
      M.ExitsTo (s.inter a (s.inter b c)) w (Res.mk B ((x, (y, z)), v)) := by
  have h : Known D b c w := ⟨g.s₂, hc, g.sw⟩
  have hl : Known D (s.inter a b) c w := ⟨g.inter s, hc, g.sw⟩
  have hr : Known D a (s.inter b c) w := ⟨g.s₁, h.inter s, g.sw⟩
  constructor
  · rintro ⟨_, _, _, ex, e⟩
    obtain ⟨_, _, _, _, he, rfl, ex'⟩ := (s.inter_assoc_le a b c).exits hE (hr.inter s) ex
    obtain ⟨π, ep, hn⟩ := Res.mk_eq_mk.mp (e.trans he)
    refine ⟨_, _, _, ex', Res.mk_eq_mk.mpr ⟨π, ?_, ?_⟩⟩
    · exact congrArg (fun p : ((X × Y) × Z) × W => ((p.1.1.1, (p.1.1.2, p.1.2)), p.2)) ep
    · simpa only [supp_prod, Finset.union_assoc] using hn
  · rintro ⟨_, _, _, ex, e⟩
    obtain ⟨_, _, _, _, he, rfl, ex'⟩ := (s.inter_assoc_ge a b c).exits hE (hl.inter s) ex
    obtain ⟨π, ep, hn⟩ := Res.mk_eq_mk.mp (e.trans he)
    refine ⟨_, _, _, ex', Res.mk_eq_mk.mpr ⟨π, ?_, ?_⟩⟩
    · exact congrArg (fun p : (X × (Y × Z)) × W => (((p.1.1, p.1.2.1), p.1.2.2), p.2)) ep
    · simpa only [supp_prod, Finset.union_assoc] using hn

theorem faults_inter_assoc (hE : M.Equivariant) (g : Known D a b w) (hc : Supports (↑D : Set 𝔸) c) :
    M.Faults (s.inter (s.inter a b) c) w ↔ M.Faults (s.inter a (s.inter b c)) w := by
  have h : Known D b c w := ⟨g.s₂, hc, g.sw⟩
  have hl : Known D (s.inter a b) c w := ⟨g.inter s, hc, g.sw⟩
  have hr : Known D a (s.inter b c) w := ⟨g.s₁, h.inter s, g.sw⟩
  exact ⟨(s.inter_assoc_le a b c).faults hE (hr.inter s),
    (s.inter_assoc_ge a b c).faults hE (hl.inter s)⟩

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem inter_assoc_ne :
    (s.inter (s.inter (⊥ : Tree S.R X) (⊥ : Tree S.R Y)) (⊥ : Tree S.R Z)).bind
      (fun p => Tree.ret (p.1.1, (p.1.2, p.2))) ≠
    s.inter (⊥ : Tree S.R X) (s.inter (⊥ : Tree S.R Y) (⊥ : Tree S.R Z)) := by
  classical
  intro e
  rw [s.inter_eq (X := X) (Y := Y) Tree.bot_ne_ret Tree.bot_ne_ret,
    s.inter_eq (X := Y) (Y := Z) Tree.bot_ne_ret Tree.bot_ne_ret,
    s.inter_eq (fun _ => (Tree.ret_ne_node _ _ _).symm) Tree.bot_ne_ret,
    s.inter_eq Tree.bot_ne_ret (fun _ => (Tree.ret_ne_node _ _ _).symm),
    Tree.bind_node] at e
  have hl := congrFun (Tree.node_inj e) s.l
  simp only [↓reduceIte, s.interL_node, Tree.bind_node] at hl
  exact Tree.bot_ne_node _ _ ((Tree.side_bot _ _ _).symm.trans hl.symm)

local instance : Nominal 𝔸 PUnit.{u + 1} := Nominal.discrete 𝔸 PUnit

private theorem join2_assoc_ne : s.join2 (s.join2 ⊥ ⊥) ⊥ ≠ s.join2 ⊥ (s.join2 ⊥ ⊥) := by
  classical
  intro e
  unfold Sched.join2 at e
  rw [s.inter_eq Tree.bot_ne_ret Tree.bot_ne_ret, Tree.bind_node,
    s.inter_eq (fun _ => (Tree.ret_ne_node _ _ _).symm) Tree.bot_ne_ret,
    s.inter_eq Tree.bot_ne_ret (fun _ => (Tree.ret_ne_node _ _ _).symm),
    Tree.bind_node, Tree.bind_node] at e
  have hl := congrFun (Tree.node_inj e) s.l
  simp only [↓reduceIte, s.interL_node, Tree.bind_node] at hl
  have hb (t : Tree S.R PUnit.{u + 1}) : s.interL (⊥ : Tree S.R PUnit.{u + 1}) t = ⊥ :=
    Tree.side_bot _ _ _
  simp only [hb, Tree.bot_bind] at hl
  exact Tree.bot_ne_node _ _ hl.symm

theorem seqS_assoc_ne :
    let t := Sched.spawnR 𝔸 (⊥ : Tree S.R PUnit.{u + 1})
    s.seqS (s.seqS t fun _ => t) (fun _ => t) ≠ s.seqS t (fun _ => s.seqS t fun _ => t) := by
  intro t e
  have h (a : Tree S.R PUnit.{u + 1}) (ha : ∀ π : FinPerm 𝔸, π • a = a) :
      (Tree.fs 𝔸 a).1 = a := Tree.fs_val (s := ∅) (fun π _ => ha π)
  have h0 := h ⊥ (fun π => Tree.smul_bot π)
  have h1 := h (s.join2 ⊥ ⊥) (by simp only [s.smul_join2, Tree.smul_bot, implies_true])
  simp only [t, Sched.spawnR, Sched.seqS, Tree.ret_bind, s.race_ret, Sched.after, h0, h1] at e
  have he := congrArg (fun p : PUnit × Th 𝔸 S => p.2.1) (Tree.ret_inj e)
  have h2 := h (s.join2 (s.join2 ⊥ ⊥) ⊥) (by simp only [s.smul_join2, Tree.smul_bot, implies_true])
  have h3 := h (s.join2 ⊥ (s.join2 ⊥ ⊥)) (by simp only [s.smul_join2, Tree.smul_bot, implies_true])
  exact join2_assoc_ne s (h2.symm.trans (he.trans h3))

end ParallelProofs
end SSA.Machine
