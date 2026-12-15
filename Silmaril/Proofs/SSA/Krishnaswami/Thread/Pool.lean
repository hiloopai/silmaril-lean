module

public import Silmaril.SSA.Krishnaswami.Thread.Pool.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Pool.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

section Rounds

variable (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M} {c : X → Tree S.R (Y ⊕ X)} {sc : Finset 𝔸}

local notation "res" e:max => Tree.bind e (Sum.elim Tree.ret (Tree.dagger c))

theorem RExitsS.proof_step {D D₁ : Finset 𝔸} {e e₁ : Tree S.R (Y ⊕ X)} {w w₁ w' : W}
    {B₀ B : Finset 𝔸} {y : Y} (hs : M.Step e w B₀ e₁ w₁) (hB₀ : Disjoint B₀ D) (hD : D ⊆ D₁)
    (h : M.RExitsS c D₁ e₁ w₁ B y w') : M.RExitsS c D e w (B₀ ∪ B) y w' := by
  cases h with
  | done h hB =>
    exact .done (Exits.step hs h) (Finset.disjoint_union_left.2 ⟨hB₀, hB.mono_right hD⟩)
  | next h hB hx hr =>
    rw [← Finset.union_assoc]
    exact .next (Exits.step hs h) (Finset.disjoint_union_left.2 ⟨hB₀, hB.mono_right hD⟩) hx hr

theorem RExitsS.proof_ret_inr {D : Finset 𝔸} {x' : X} {w w' : W} {B : Finset 𝔸} {y : Y}
    (hx : supp x' ⊆ D) (h : M.RExitsS c D (c x') w B y w') :
    M.RExitsS c D (Tree.ret (Sum.inr x')) w B y w' := by
  have := RExitsS.next (Exits.ret (Sum.inr x') w) (Finset.disjoint_empty_left D) hx h
  rwa [Finset.empty_union] at this

theorem RExitsS.proof_silent (hcs : FunSupports (↑sc : Set 𝔸) c) {D : Finset 𝔸} (hD : sc ⊆ D)
    {x x' : X} {w w' : W} {B : Finset 𝔸} {y : Y} (hs : Tree.Silent c x x') (hx : supp x ⊆ D)
    (h : M.RExitsS c D (c x') w B y w') : M.RExitsS c D (c x) w B y w' := by
  induction hs with
  | refl => exact h
  | @step x x₁ x' h1 _ ih =>
    have hsup := hcs.apply x
    rw [h1] at hsup
    have hx₁ : supp x₁ ⊆ D :=
      (supp_subset_of_supports_ret_inr hsup).trans (Finset.union_subset hD hx)
    rw [h1]
    exact RExitsS.proof_ret_inr hx₁ (ih hx₁ h)

theorem ExitsAv.proof_roundsS (hcs : FunSupports (↑sc : Set 𝔸) c)
    {D : Finset 𝔸} {t : Tree S.R Y} {w w' : W} {B : Finset 𝔸} {y : Y}
    (h : M.ExitsAv D t w B y w') :
    ∀ (e : Tree S.R (Y ⊕ X)) (s : Finset 𝔸), sc ⊆ D → t = res e → Supports (↑s : Set 𝔸) e →
      s ⊆ D → M.RExitsS c D e w B y w' := by
  induction h with
  | ret D y w =>
    intro e s hD he hs hsD
    refine res_normal (t := Tree.ret y) (G := fun e => ∀ s : Finset 𝔸,
        Supports (↑s : Set 𝔸) e → s ⊆ D → M.RExitsS c D e w ∅ y w) hcs hD
      (fun h => Tree.bot_ne_ret y h.symm) ?_ ?_ e s he hs hsD s hs hsD
    · intro x' x'' hsil hG s hs hsD
      have hx' := (supp_subset_of_supports_ret_inr hs).trans hsD
      exact RExitsS.proof_ret_inr hx' (RExitsS.proof_silent hcs hD hsil hx'
        (hG (sc ∪ supp x'') (hcs.apply x'')
          (Finset.union_subset hD (silent_supp hcs hsil hx' hD))))
    · intro e _ he _ _ hterm s _ _
      rcases Tree.cases e with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
      · rw [Tree.bot_bind] at he
        exact (Tree.bot_ne_ret y he.symm).elim
      · cases z with
        | inl y' =>
          rw [Tree.ret_bind] at he
          obtain rfl : y = y' := Tree.ret_inj he
          exact .done (Exits.ret _ _) (Finset.disjoint_empty_left _)
        | inr x' => exact (hterm x' rfl).elim
      · rw [Tree.bind_node] at he
        exact (Tree.ret_ne_node y a _ he).elim
  | @step D t t₁ w w₁ w'' B₀ N B' y hstep hdis hrest ih =>
    intro e s hD he hs hsD
    refine res_normal (t := t) (G := fun e => ∀ s : Finset 𝔸,
        Supports (↑s : Set 𝔸) e → s ⊆ D → M.RExitsS c D e w (B₀ ∪ B') y w'') hcs hD
      (by rintro rfl; exact M.not_step_bot hstep.step) ?_ ?_ e s he hs hsD s hs hsD
    · intro x' x'' hsil hG s hs hsD
      have hx' := (supp_subset_of_supports_ret_inr hs).trans hsD
      exact RExitsS.proof_ret_inr hx' (RExitsS.proof_silent hcs hD hsil hx'
        (hG (sc ∪ supp x'') (hcs.apply x'')
          (Finset.union_subset hD (silent_supp hcs hsil hx' hD))))
    · intro e _ he _ _ hterm s hs hsD
      subst he
      rcases Tree.cases e with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
      · rw [Tree.bot_bind] at hstep
        exact (M.not_step_bot hstep.step).elim
      · cases z with
        | inl y' =>
          rw [Tree.ret_bind] at hstep
          exact (M.not_step_ret hstep.step).elim
        | inr x' => exact (hterm x' rfl).elim
      · obtain ⟨b, rfl, hstep'⟩ := hstep.of_bind_node hs (hdis.mono_right hsD)
        have hsub : D ⊆ D ∪ supp w ∪ N := Finset.subset_union_left.trans Finset.subset_union_left
        exact RExitsS.proof_step hstep'.step hdis hsub
          (ih (κ b) _ (hD.trans hsub) rfl (hstep'.supports hs)
            (Finset.union_subset_union (hsD.trans Finset.subset_union_left)
              (Finset.Subset.refl _)))

theorem RHaltsS.proof_step {P : S.Act → W → Prop} {D D₁ : Finset 𝔸} {e e₁ : Tree S.R (Y ⊕ X)}
    {w w₁ : W} {B₀ : Finset 𝔸} (hs : M.Step e w B₀ e₁ w₁) (hB₀ : Disjoint B₀ D) (hD : D ⊆ D₁)
    (h : M.RHaltsS P c D₁ e₁ w₁) : M.RHaltsS P c D e w := by
  cases h with
  | here h => exact .here (Halts.step hs h)
  | next h hB hx hr =>
    exact .next (Exits.step hs h) (Finset.disjoint_union_left.2 ⟨hB₀, hB.mono_right hD⟩) hx hr

theorem RHaltsS.proof_ret_inr {P : S.Act → W → Prop} {D : Finset 𝔸} {x' : X} {w : W}
    (hx : supp x' ⊆ D) (h : M.RHaltsS P c D (c x') w) :
    M.RHaltsS P c D (Tree.ret (Sum.inr x')) w :=
  RHaltsS.next (Exits.ret (Sum.inr x') w) (Finset.disjoint_empty_left D) hx h

theorem RHaltsS.proof_silent {P : S.Act → W → Prop} (hcs : FunSupports (↑sc : Set 𝔸) c)
    {D : Finset 𝔸} (hD : sc ⊆ D) {x x' : X} {w : W} (hs : Tree.Silent c x x')
    (hx : supp x ⊆ D) (h : M.RHaltsS P c D (c x') w) : M.RHaltsS P c D (c x) w := by
  induction hs with
  | refl => exact h
  | @step x x₁ x' h1 _ ih =>
    have hsup := hcs.apply x
    rw [h1] at hsup
    have hx₁ : supp x₁ ⊆ D :=
      (supp_subset_of_supports_ret_inr hsup).trans (Finset.union_subset hD hx)
    rw [h1]
    exact RHaltsS.proof_ret_inr hx₁ (ih hx₁ h)

theorem ReachesAv.proof_roundsS {P : S.Act → W → Prop} (hcs : FunSupports (↑sc : Set 𝔸) c)
    {D : Finset 𝔸} {t t'' : Tree S.R Y} {w w'' : W} {a : S.Act} {κ'' : S.R a → Tree S.R Y}
    (h : M.ReachesAv D t w t'' w'') (ht'' : t'' = Tree.node a κ'') (hP : P a w'') :
    ∀ (e : Tree S.R (Y ⊕ X)) (s : Finset 𝔸), sc ⊆ D → t = res e → Supports (↑s : Set 𝔸) e →
      s ⊆ D → M.RHaltsS P c D e w := by
  induction h with
  | refl D t w =>
    intro e s hD he hs hsD
    subst ht''
    refine res_normal (t := Tree.node a κ'') (G := fun e => ∀ s : Finset 𝔸,
        Supports (↑s : Set 𝔸) e → s ⊆ D → M.RHaltsS P c D e w) hcs hD
      (fun h => Tree.bot_ne_node a κ'' h.symm) ?_ ?_ e s he hs hsD s hs hsD
    · intro x' x'' hsil hG s hs hsD
      have hx' := (supp_subset_of_supports_ret_inr hs).trans hsD
      exact RHaltsS.proof_ret_inr hx' (RHaltsS.proof_silent hcs hD hsil hx'
        (hG (sc ∪ supp x'') (hcs.apply x'')
          (Finset.union_subset hD (silent_supp hcs hsil hx' hD))))
    · intro e _ he _ _ hterm s _ _
      rcases Tree.cases e with rfl | ⟨z, rfl⟩ | ⟨a₀, κ, rfl⟩
      · rw [Tree.bot_bind] at he
        exact (Tree.bot_ne_node a κ'' he.symm).elim
      · cases z with
        | inl y' =>
          rw [Tree.ret_bind] at he
          exact (Tree.ret_ne_node _ a κ'' he.symm).elim
        | inr x' => exact (hterm x' rfl).elim
      · rw [Tree.bind_node] at he
        obtain rfl := Tree.node_act_inj he
        exact .here ⟨_, w, a, κ, Reaches.refl _ _, rfl, hP⟩
  | @step D t t₁ t'' w w₁ w'' B₀ N hstep hdis hrest ih =>
    intro e s hD he hs hsD
    refine res_normal (t := t) (G := fun e => ∀ s : Finset 𝔸,
        Supports (↑s : Set 𝔸) e → s ⊆ D → M.RHaltsS P c D e w) hcs hD
      (by rintro rfl; exact M.not_step_bot hstep.step) ?_ ?_ e s he hs hsD s hs hsD
    · intro x' x'' hsil hG s hs hsD
      have hx' := (supp_subset_of_supports_ret_inr hs).trans hsD
      exact RHaltsS.proof_ret_inr hx' (RHaltsS.proof_silent hcs hD hsil hx'
        (hG (sc ∪ supp x'') (hcs.apply x'')
          (Finset.union_subset hD (silent_supp hcs hsil hx' hD))))
    · intro e _ he _ _ hterm s hs hsD
      subst he
      rcases Tree.cases e with rfl | ⟨z, rfl⟩ | ⟨a₀, κ, rfl⟩
      · rw [Tree.bot_bind] at hstep
        exact (M.not_step_bot hstep.step).elim
      · cases z with
        | inl y' =>
          rw [Tree.ret_bind] at hstep
          exact (M.not_step_ret hstep.step).elim
        | inr x' => exact (hterm x' rfl).elim
      · obtain ⟨b, rfl, hstep'⟩ := hstep.of_bind_node hs (hdis.mono_right hsD)
        have hsub : D ⊆ D ∪ supp w ∪ N := Finset.subset_union_left.trans Finset.subset_union_left
        exact RHaltsS.proof_step hstep'.step hdis hsub
          (ih ht'' hP (κ b) _ (hD.trans hsub) rfl (hstep'.supports hs)
            (Finset.union_subset_union (hsD.trans Finset.subset_union_left)
              (Finset.Subset.refl _)))

end Rounds

section Node

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

theorem proof_step_node_iff {a : S.Act} {κ : S.R a → Tree S.R X} {w w' : W} {B : Finset 𝔸}
    {c' : Tree S.R X} :
    M.Step (Tree.node a κ) w B c' w' ↔
      ∃ b, M.ActStep a w B b w' ∧ Avoids B (Tree.node a κ) ∧ c' = κ b := by
  constructor
  · rintro ⟨a', κ', O, b, e, hO, hmem, hsub, hav, hdis, rfl⟩
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact ⟨b, ⟨O, hO, hmem, hsub, hdis⟩, hav, rfl⟩
  · rintro ⟨b, ⟨O, hO, hmem, hsub, hdis⟩, hav, rfl⟩
    exact ⟨a, κ, O, b, rfl, hO, hmem, hsub, hav, hdis, rfl⟩

theorem proof_exits_node_iff {a : S.Act} {κ : S.R a → Tree S.R X} {w w' : W} {B : Finset 𝔸} {z : X} :
    M.Exits (Tree.node a κ) w B z w' ↔
      ∃ B₀ b w₁ B₁, M.ActStep a w B₀ b w₁ ∧ Avoids B₀ (Tree.node a κ) ∧
        M.Exits (κ b) w₁ B₁ z w' ∧ B = B₀ ∪ B₁ := by
  constructor
  · intro h
    rcases h.inv with ⟨e, -, -⟩ | ⟨B₀, e₁, w₁, B₁, hs, hex, rfl⟩
    · exact (Tree.ret_ne_node z a κ e.symm).elim
    · obtain ⟨b, hact, hav, rfl⟩ := proof_step_node_iff.1 hs
      exact ⟨B₀, b, w₁, B₁, hact, hav, hex, rfl⟩
  · rintro ⟨B₀, b, w₁, B₁, hact, hav, hex, rfl⟩
    exact Exits.step (proof_step_node_iff.2 ⟨b, hact, hav, rfl⟩) hex

theorem proof_halts_node_iff {P : S.Act → W → Prop} {a : S.Act} {κ : S.R a → Tree S.R X} {w : W} :
    M.Halts P (Tree.node a κ) w ↔
      P a w ∨ ∃ B b w', M.ActStep a w B b w' ∧ Avoids B (Tree.node a κ) ∧ M.Halts P (κ b) w' := by
  constructor
  · rintro ⟨c', w', a', κ', hr, hc', hP⟩
    generalize hc : Tree.node a κ = c at hr
    cases hr with
    | refl =>
      obtain rfl := Tree.node_act_inj (hc.trans hc')
      exact Or.inl hP
    | step hstep hr' =>
      subst hc
      obtain ⟨b, hact, hav, rfl⟩ := proof_step_node_iff.1 hstep
      exact Or.inr ⟨_, b, _, hact, hav, _, _, a', κ', hr', hc', hP⟩
  · rintro (hP | ⟨B, b, w', hact, hav, hh⟩)
    · exact ⟨_, w, a, κ, Reaches.refl _ _, rfl, hP⟩
    · exact Halts.step (proof_step_node_iff.2 ⟨b, hact, hav, rfl⟩) hh

theorem proof_diverges_node_iff {a : S.Act} {κ : S.R a → Tree S.R X} {w : W} :
    M.Diverges (Tree.node a κ) w ↔
      ∃ B b w', M.ActStep a w B b w' ∧ Avoids B (Tree.node a κ) ∧ M.Diverges (κ b) w' := by
  constructor
  · intro h
    rcases h.unfold with h0 | ⟨B, c₁, w₁, hs, hd⟩
    · exact (Tree.bot_ne_node a κ h0.symm).elim
    · obtain ⟨b, hact, hav, rfl⟩ := proof_step_node_iff.1 hs
      exact ⟨B, b, w₁, hact, hav, hd⟩
  · rintro ⟨B, b, w', hact, hav, hd⟩
    exact Diverges.step (proof_step_node_iff.2 ⟨b, hact, hav, rfl⟩) hd

theorem proof_not_halts_of_not_node {P : S.Act → W → Prop} {c : Tree S.R X} {w : W}
    (hn : ∀ a κ, c ≠ Tree.node a κ) : ¬ M.Halts P c w := by
  rintro ⟨c', w', a, κ, hr, hc, -⟩
  cases hr with
  | refl => exact hn a κ hc
  | step hs _ =>
    obtain ⟨a', κ', _, _, e, -⟩ := hs
    exact hn a' κ' e

theorem proof_not_halts_ret {P : S.Act → W → Prop} {x : X} {w : W} :
    ¬ M.Halts P (Tree.ret x : Tree S.R X) w :=
  proof_not_halts_of_not_node fun a κ => Tree.ret_ne_node x a κ

theorem proof_not_halts_bot {P : S.Act → W → Prop} {w : W} : ¬ M.Halts P (⊥ : Tree S.R X) w :=
  proof_not_halts_of_not_node fun a κ => Tree.bot_ne_node a κ

theorem proof_exits_node_ret {Z : Type u} [Nominal 𝔸 Z] {a : S.Act} {f : S.R a → Z} {w w' : W}
    {B : Finset 𝔸} {z : Z} :
    M.Exits (Tree.node a fun b => Tree.ret (f b)) w B z w' ↔
      ∃ b, M.ActStep a w B b w' ∧
        Avoids B (Tree.node a fun b => (Tree.ret (f b) : Tree S.R Z)) ∧ z = f b := by
  rw [proof_exits_node_iff]
  constructor
  · rintro ⟨B₀, b, w₁, B₁, hact, hav, hex, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := M.exits_ret_iff.1 hex
    rw [Finset.union_empty]
    exact ⟨b, hact, hav, rfl⟩
  · rintro ⟨b, hact, hav, rfl⟩
    exact ⟨B, b, w', ∅, hact, hav, Exits.ret _ _, (Finset.union_empty B).symm⟩

theorem proof_halts_node_ret {Z : Type u} [Nominal 𝔸 Z] {P : S.Act → W → Prop} {a : S.Act}
    {f : S.R a → Z} {w : W} :
    M.Halts P (Tree.node a fun b => (Tree.ret (f b) : Tree S.R Z)) w ↔ P a w := by
  rw [proof_halts_node_iff]
  constructor
  · rintro (h | ⟨B, b, w', -, -, h⟩)
    · exact h
    · exact (proof_not_halts_ret h).elim
  · exact Or.inl

theorem proof_faults_node_ret {Z : Type u} [Nominal 𝔸 Z] {a : S.Act} {f : S.R a → Z} {w : W} :
    M.Faults (Tree.node a fun b => (Tree.ret (f b) : Tree S.R Z)) w ↔ M.step a w = none :=
  proof_halts_node_ret (P := fun a w => M.step a w = none)

theorem proof_blocked_node_ret {Z : Type u} [Nominal 𝔸 Z] {a : S.Act} {f : S.R a → Z} {w : W} :
    M.Blocked (Tree.node a fun b => (Tree.ret (f b) : Tree S.R Z)) w ↔ M.step a w = some ∅ :=
  proof_halts_node_ret (P := fun a w => M.step a w = some ∅)

theorem proof_not_diverges_node_ret {Z : Type u} [Nominal 𝔸 Z] {a : S.Act} {f : S.R a → Z} {w : W} :
    ¬ M.Diverges (Tree.node a fun b => (Tree.ret (f b) : Tree S.R Z)) w := by
  intro h
  obtain ⟨B, b, w', -, -, hd⟩ := proof_diverges_node_iff.1 h
  exact M.not_diverges_ret hd

end Node

section Sched

variable {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem proof_pick_step {E : ThrSet 𝔸} {w w' : W} {B : Finset 𝔸} {i : Thr 𝔸} :
    M.withSched.ActStep ⟨.inr .pick, E⟩ w B i w' ↔ i ∈ E.set ∧ B = ∅ ∧ w' = w := by
  constructor
  · rintro ⟨O, hO, hmem, hsub, -⟩
    obtain rfl : pickSet E w = O := Option.some.inj hO
    obtain ⟨j, hj, heq⟩ := hmem
    obtain ⟨e, rfl⟩ := res_eq_empty heq hsub
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨hj, rfl, rfl⟩
  · rintro ⟨hi, rfl, rfl⟩
    exact ⟨pickSet E w', rfl, ⟨i, hi, rfl⟩, Finset.empty_subset _, Finset.disjoint_empty_left _⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem proof_fresh_act {w : W} {b : 𝔸} (hb : b ∉ supp w) :
    M.withSched.ActStep ⟨.inr .fresh, PUnit.unit⟩ w {b} b w := by
  refine ⟨newSet w, rfl, ⟨b, hb, rfl⟩, ?_, Finset.disjoint_singleton_left.2 hb⟩
  show ({b} : Finset 𝔸) ⊆ supp (𝔸 := 𝔸) ((b, w) : 𝔸 × W)
  rw [supp_prod, supp_name]
  exact Finset.subset_union_left

end Sched

end Machine

section Turn

variable {X : Type u} [Nominal 𝔸 X]

omit [Infinite 𝔸] in
theorem proof_body_turn {σ : St 𝔸 S X} (h : ¬ ∃ x, σ.Done x) :
    body σ = Tree.node (⟨.inr .pick, ⟨σ.enabled⟩⟩ : (schedSig 𝔸 S).Act) fun i => turn σ i :=
  body_pick h

omit [Infinite 𝔸] in
theorem proof_turn_bot {σ : St 𝔸 S X} {i : Thr 𝔸} (ht : σ.tree i = some ⊥) : turn σ i = ⊥ := by
  unfold turn
  rw [step_bot ht, Tree.bot_bind]

omit [Infinite 𝔸] in
theorem proof_turn_base {σ : St 𝔸 S X} {i : Thr 𝔸} {k : S.Kind} {v : S.Arg k}
    {κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ)) :
    turn σ i = Tree.node ⟨.inl k, v⟩ fun b => Tree.ret (Sum.inr (σ.setTree i (κ b))) := by
  unfold turn
  rw [step_node ht, stepNode_base, Tree.bind_node]
  simp only [Tree.ret_bind]

omit [Infinite 𝔸] in
theorem proof_turn_fork {σ : St 𝔸 S X} {i : Thr 𝔸}
    {κ : (thrSig 𝔸 S).R ⟨.inr .fork, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .fork, PUnit.unit⟩ κ)) :
    turn σ i = Tree.node ⟨.inr .fresh, PUnit.unit⟩ fun a =>
      Tree.ret (Sum.inr ((σ.setTree i (κ (Sum.inl a))).addThr a (κ (Sum.inr PUnit.unit)))) := by
  unfold turn
  rw [step_node ht, stepNode_fork, Tree.bind_node]
  simp only [Tree.ret_bind]

omit [Infinite 𝔸] in
theorem proof_turn_newlock {σ : St 𝔸 S X} {i : Thr 𝔸}
    {κ : (thrSig 𝔸 S).R ⟨.inr .newlock, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .newlock, PUnit.unit⟩ κ)) :
    turn σ i = Tree.node ⟨.inr .fresh, PUnit.unit⟩ fun ℓ =>
      Tree.ret (Sum.inr ((σ.setTree i (κ ℓ)).setLock ℓ LockSt.free)) := by
  unfold turn
  rw [step_node ht, stepNode_newlock, Tree.bind_node]
  simp only [Tree.ret_bind]

omit [Infinite 𝔸] in
theorem proof_turn_of_pos {σ σ₁ : St 𝔸 S X} {i : Thr 𝔸} {a : (thrSig 𝔸 S).Act}
    {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X} {p : Prop}
    (ht : σ.tree i = some (Tree.node a κ)) (hs : stepNode σ i a κ = retIf p σ₁) (hp : p) :
    turn σ i = Tree.ret (Sum.inr σ₁) := by
  unfold turn
  rw [step_node ht, hs, retIf_pos hp, Tree.ret_bind]

omit [Infinite 𝔸] in
theorem proof_turn_of_neg {σ σ₁ : St 𝔸 S X} {i : Thr 𝔸} {a : (thrSig 𝔸 S).Act}
    {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X} {p : Prop}
    (ht : σ.tree i = some (Tree.node a κ)) (hs : stepNode σ i a κ = retIf p σ₁) (hp : ¬ p) :
    ∃ g, turn σ i = Tree.node ⟨.inr .abort, PUnit.unit⟩ g := by
  unfold turn
  rw [step_node ht, hs, retIf_neg hp]
  unfold abort
  rw [Tree.bind_node]
  exact ⟨_, rfl⟩

theorem proof_turn_supports {σ : St 𝔸 S X} {i : Thr 𝔸} (hi : i ∈ σ.threads) :
    Supports ((supp σ : Finset 𝔸) : Set 𝔸) (turn σ i) := by
  intro π hπ
  have hσ : π • σ = σ := smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 ha)
  have hi' : π • i = i := by
    cases i with
    | inl a =>
      show (Sum.inl (π a) : Thr 𝔸) = Sum.inl a
      rw [hπ a (Finset.mem_coe.2
        (St.thr_dom_subset (supp_supports σ) (St.inl_mem_threads.1 hi)))]
    | inr u => rfl
  unfold turn
  rw [Tree.smul_bind, smul_step, hσ, hi']
  congr 1
  funext σ'
  rw [Tree.smul_ret]
  show Tree.ret (Sum.inr (π • π⁻¹ • σ')) = _
  rw [smul_inv_smul]

theorem proof_avoids_turn {σ : St 𝔸 S X} {i : Thr 𝔸} {t : Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some t) {B : Finset 𝔸} (hB : Disjoint B (supp σ)) : Avoids B (turn σ i) :=
  ⟨supp σ, proof_turn_supports (St.mem_threads.2 ⟨t, ht⟩), hB⟩

omit [Infinite 𝔸] in
theorem proof_body_fs :
    FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) (body (𝔸 := 𝔸) (S := S) (X := X)) :=
  fun π _ σ => smul_body π σ

omit [Infinite 𝔸] in
theorem proof_resume_fs : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
    (Sum.elim Tree.ret run : X ⊕ St 𝔸 S X → Tree (schedSig 𝔸 S).R X) :=
  (proof_body_fs (X := X)).resume

theorem proof_avoids_body (σ : St 𝔸 S X) : Avoids (∅ : Finset 𝔸) (body σ) :=
  ⟨∅ ∪ supp σ, proof_body_fs.apply σ, Finset.disjoint_empty_left _⟩

omit [Infinite 𝔸] in
theorem St.proof_not_done_of_enabled {σ : St 𝔸 S X} {i : Thr 𝔸} (h : σ.Enabled i) :
    ¬ ∃ x, σ.Done x := by
  obtain ⟨t, ht, hen⟩ := h
  rintro ⟨x, hx⟩
  exact hen.1 ((St.done_iff.1 hx).2 i t ht)

omit [Infinite 𝔸] in
theorem St.JoinReady.proof_joinable {σ : St 𝔸 S X} {a : 𝔸} (h : σ.JoinReady a) : σ.Joinable a := by
  obtain ⟨t, ht, -⟩ := h
  exact ⟨t, ht⟩

omit [Infinite 𝔸] in
theorem St.JoinWait.proof_joinable {σ : St 𝔸 S X} {a : 𝔸} (h : σ.JoinWait a) : σ.Joinable a := by
  obtain ⟨t, ht, -⟩ := h
  exact ⟨t, ht⟩

omit [Infinite 𝔸] in
theorem St.JoinReady.proof_not_joinWait {σ : St 𝔸 S X} {a : 𝔸} (h : σ.JoinReady a) :
    ¬ σ.JoinWait a := by
  obtain ⟨t, ht, he⟩ := h
  rintro ⟨t', ht', hne⟩
  obtain rfl : t = t' := congrArg Prod.fst (Option.some.inj (ht.symm.trans ht'))
  exact hne he

end Turn

namespace Machine

section TurnRuns

variable {X : Type u} [Nominal 𝔸 X] {M : Machine 𝔸 S W} {σ σ' : St 𝔸 S X} {i : Thr 𝔸}
  {t : Tree (thrSig 𝔸 S).R X} {w w' : W} {B : Finset 𝔸}

theorem proof_turn_cases (M : Machine 𝔸 S W) (w : W) (ht : σ.tree i = some t) (hen : σ.EnabledT t) :
    (t = ⊥ ∧ turn σ i = ⊥) ∨
    (∃ (k : S.Kind) (v : S.Arg k) (κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X),
      t = Tree.node ⟨.inl k, v⟩ κ ∧
      turn σ i = Tree.node ⟨.inl k, v⟩ fun b => Tree.ret (Sum.inr (σ.setTree i (κ b)))) ∨
    (∃ f : 𝔸 → St 𝔸 S X,
      turn σ i = Tree.node ⟨.inr .fresh, PUnit.unit⟩ (fun a => Tree.ret (Sum.inr (f a))) ∧
      ∀ a, a ∉ supp σ → a ∉ supp w → PoolStep M σ w {a} (f a) w) ∨
    (∃ σ₁, turn σ i = Tree.ret (Sum.inr σ₁) ∧ PoolStep M σ w ∅ σ₁ w) ∨
    ((∃ g, turn σ i = Tree.node ⟨.inr .abort, PUnit.unit⟩ g) ∧ PoolFault M σ w) := by
  rcases thr_cases t with rfl | ⟨x, rfl⟩ | ⟨k₀, v, κ, rfl⟩ | ⟨κ, rfl⟩ | ⟨κ, rfl⟩ | ⟨a, κ, rfl⟩ |
    ⟨a, κ, rfl⟩ | ⟨κ, rfl⟩ | ⟨ℓ, κ, rfl⟩ | ⟨ℓ, κ, rfl⟩ | ⟨ℓ, κ, rfl⟩
  · exact Or.inl ⟨rfl, proof_turn_bot ht⟩
  · exact (hen.1 (ended_ret x)).elim
  · exact Or.inr (Or.inl ⟨k₀, v, κ, rfl, proof_turn_base ht⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, proof_turn_fork ht, fun a h1 h2 => PoolStep.fork ht h1 h2⟩))
  · exact (hen.1 (ended_stop κ)).elim
  · by_cases hp : σ.JoinReady a
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, proof_turn_of_pos ht (stepNode_join σ i a κ) hp, PoolStep.join ht hp⟩)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr
        ⟨proof_turn_of_neg ht (stepNode_join σ i a κ) hp, PoolFault.join ht ?_⟩)))
      rintro ⟨t', ht'⟩
      by_cases he : Ended t'.1
      · exact hp ⟨t', ht', he⟩
      · exact St.enabledT_join_iff.1 hen ⟨t', ht', he⟩
  · by_cases hp : σ.Joinable a
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, proof_turn_of_pos ht (stepNode_detach σ i a κ) hp, PoolStep.detach ht hp⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨proof_turn_of_neg ht (stepNode_detach σ i a κ) hp, PoolFault.detach ht hp⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨_, proof_turn_newlock ht, fun ℓ h1 h2 => PoolStep.newlock ht h1 h2⟩))
  · by_cases hp : σ.lk.val ℓ = some LockSt.free
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, proof_turn_of_pos ht (stepNode_acquire σ i ℓ κ) hp, PoolStep.acquire ht hp⟩)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr
        ⟨proof_turn_of_neg ht (stepNode_acquire σ i ℓ κ) hp, PoolFault.acquire ht ?_⟩)))
      have hh := St.enabledT_acquire_iff.1 hen
      cases hl : σ.lk.val ℓ with
      | none => rfl
      | some s =>
        cases s with
        | free => exact (hp hl).elim
        | held => exact (hh hl).elim
  · by_cases hp : σ.lk.val ℓ = some LockSt.held
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, proof_turn_of_pos ht (stepNode_release σ i ℓ κ) hp, PoolStep.release ht hp⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨proof_turn_of_neg ht (stepNode_release σ i ℓ κ) hp, PoolFault.release ht hp⟩)))
  · by_cases hp : σ.lk.val ℓ = some LockSt.free
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, proof_turn_of_pos ht (stepNode_destroy σ i ℓ κ) hp, PoolStep.destroy ht hp⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨proof_turn_of_neg ht (stepNode_destroy σ i ℓ κ) hp, PoolFault.destroy ht hp⟩)))

theorem proof_turn_exits (ht : σ.tree i = some t) (hen : σ.EnabledT t) {z : X ⊕ St 𝔸 S X}
    (h : M.withSched.Exits (turn σ i) w B z w') :
    ∃ σ₁, z = Sum.inr σ₁ ∧ (Disjoint B (supp σ) → PoolStep M σ w B σ₁ w') := by
  rcases proof_turn_cases M w ht hen with ⟨-, e⟩ | ⟨k, v, κ, rfl, e⟩ | ⟨f, e, hf⟩ | ⟨σ₁, e, hs⟩ |
    ⟨⟨g, e⟩, -⟩
  · rw [e] at h
    exact (M.withSched.not_exits_bot h).elim
  · rw [e] at h
    obtain ⟨b, hact, -, rfl⟩ := proof_exits_node_ret.1 h
    exact ⟨_, rfl, fun hB => PoolStep.base ht hact hB⟩
  · rw [e] at h
    obtain ⟨b, hact, -, rfl⟩ := proof_exits_node_ret.1 h
    obtain ⟨rfl, rfl, hb⟩ := fresh_step hact
    exact ⟨_, rfl, fun hB => hf b (Finset.disjoint_singleton_left.1 hB) hb⟩
  · rw [e] at h
    obtain ⟨rfl, rfl, rfl⟩ := M.withSched.exits_ret_iff.1 h
    exact ⟨σ₁, rfl, fun _ => hs⟩
  · rw [e] at h
    obtain ⟨B₀, b, w₁, B₁, ⟨O, hO, -⟩, -⟩ := proof_exits_node_iff.1 h
    cases hO

theorem proof_turn_faults (ht : σ.tree i = some t) (hen : σ.EnabledT t)
    (h : M.withSched.Faults (turn σ i) w) : PoolFault M σ w := by
  rcases proof_turn_cases M w ht hen with ⟨-, e⟩ | ⟨k, v, κ, rfl, e⟩ | ⟨f, e, -⟩ | ⟨σ₁, e, -⟩ | ⟨-, hf⟩
  · rw [e] at h
    exact (M.withSched.not_faults_bot h).elim
  · rw [e] at h
    have h' := proof_faults_node_ret.1 h
    exact PoolFault.base ht h'
  · rw [e] at h
    cases proof_faults_node_ret.1 h
  · rw [e] at h
    exact (M.withSched.not_faults_ret h).elim
  · exact hf

theorem proof_turn_blocked (ht : σ.tree i = some t) (hen : σ.EnabledT t)
    (h : M.withSched.Blocked (turn σ i) w) :
    ∃ (k : S.Kind) (v : S.Arg k) (κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X),
      t = Tree.node ⟨.inl k, v⟩ κ ∧ M.step ⟨k, v⟩ w = some ∅ := by
  rcases proof_turn_cases M w ht hen with ⟨-, e⟩ | ⟨k, v, κ, rfl, e⟩ | ⟨f, e, -⟩ | ⟨σ₁, e, -⟩ |
    ⟨⟨g, e⟩, -⟩
  · rw [e] at h
    exact (proof_not_halts_bot h).elim
  · rw [e] at h
    have h' := proof_blocked_node_ret.1 h
    exact ⟨k, v, κ, rfl, h'⟩
  · rw [e] at h
    exact (fresh_ne_empty w (proof_blocked_node_ret.1 h)).elim
  · rw [e] at h
    exact (not_blocked_ret' h).elim
  · rw [e] at h
    rcases proof_halts_node_iff.1 h with h0 | ⟨B, b, w', ⟨O, hO, -⟩, -⟩
    · cases h0
    · cases hO

theorem proof_turn_diverges (ht : σ.tree i = some t) (hen : σ.EnabledT t)
    (h : M.withSched.Diverges (turn σ i) w) : t = ⊥ := by
  rcases proof_turn_cases M w ht hen with ⟨e, -⟩ | ⟨k, v, κ, rfl, e⟩ | ⟨f, e, -⟩ | ⟨σ₁, e, -⟩ |
    ⟨⟨g, e⟩, -⟩
  · exact e
  · rw [e] at h
    exact (proof_not_diverges_node_ret h).elim
  · rw [e] at h
    exact (proof_not_diverges_node_ret h).elim
  · rw [e] at h
    exact (M.withSched.not_diverges_ret h).elim
  · rw [e] at h
    obtain ⟨B, b, w', ⟨O, hO, -⟩, -⟩ := proof_diverges_node_iff.1 h
    cases hO

theorem PoolStep.proof_turn (h : PoolStep M σ w B σ' w') :
    ∃ i, σ.Enabled i ∧ M.withSched.Exits (turn σ i) w B (Sum.inr σ') w' := by
  cases h with
  | base ht hact hB =>
    have hav := proof_avoids_turn ht hB
    refine ⟨_, ⟨_, ht, St.enabledT_base _ _ _ _⟩, ?_⟩
    rw [proof_turn_base ht] at hav ⊢
    exact proof_exits_node_ret.2 ⟨_, hact, hav, rfl⟩
  | fork ht ha hw =>
    have hav := proof_avoids_turn ht (Finset.disjoint_singleton_left.2 ha)
    refine ⟨_, ⟨_, ht, St.enabledT_fork _ _⟩, ?_⟩
    rw [proof_turn_fork ht] at hav ⊢
    exact proof_exits_node_ret.2 ⟨_, proof_fresh_act hw, hav, rfl⟩
  | join ht hp =>
    refine ⟨_, ⟨_, ht, St.enabledT_join_iff.2 hp.proof_not_joinWait⟩, ?_⟩
    rw [proof_turn_of_pos ht (stepNode_join _ _ _ _) hp]
    exact Exits.ret _ _
  | detach ht hp =>
    refine ⟨_, ⟨_, ht, St.enabledT_detach _ _ _⟩, ?_⟩
    rw [proof_turn_of_pos ht (stepNode_detach _ _ _ _) hp]
    exact Exits.ret _ _
  | newlock ht hl hw =>
    have hav := proof_avoids_turn ht (Finset.disjoint_singleton_left.2 hl)
    refine ⟨_, ⟨_, ht, St.enabledT_newlock _ _⟩, ?_⟩
    rw [proof_turn_newlock ht] at hav ⊢
    exact proof_exits_node_ret.2 ⟨_, proof_fresh_act hw, hav, rfl⟩
  | acquire ht hp =>
    refine ⟨_, ⟨_, ht, St.enabledT_acquire_iff.2 (by rw [hp]; exact fun h => nomatch h)⟩, ?_⟩
    rw [proof_turn_of_pos ht (stepNode_acquire _ _ _ _) hp]
    exact Exits.ret _ _
  | release ht hp =>
    refine ⟨_, ⟨_, ht, St.enabledT_release _ _ _⟩, ?_⟩
    rw [proof_turn_of_pos ht (stepNode_release _ _ _ _) hp]
    exact Exits.ret _ _
  | destroy ht hp =>
    refine ⟨_, ⟨_, ht, St.enabledT_destroy _ _ _⟩, ?_⟩
    rw [proof_turn_of_pos ht (stepNode_destroy _ _ _ _) hp]
    exact Exits.ret _ _

theorem proof_faults_abort {Y : Type u} [Nominal 𝔸 Y]
    {g : (schedSig 𝔸 S).R ⟨.inr .abort, PUnit.unit⟩ → Tree (schedSig 𝔸 S).R Y} :
    M.withSched.Faults (Tree.node ⟨.inr .abort, PUnit.unit⟩ g) w :=
  ⟨_, w, _, g, Reaches.refl _ _, rfl, rfl⟩

theorem PoolFault.proof_turn (h : PoolFault M σ w) :
    ∃ i, σ.Enabled i ∧ M.withSched.Faults (turn σ i) w := by
  cases h with
  | base ht hs =>
    refine ⟨_, ⟨_, ht, St.enabledT_base _ _ _ _⟩, ?_⟩
    rw [proof_turn_base ht]
    exact proof_faults_node_ret.2 hs
  | join ht hn =>
    refine ⟨_, ⟨_, ht, St.enabledT_join_iff.2 fun hw => hn hw.proof_joinable⟩, ?_⟩
    obtain ⟨g, e⟩ := proof_turn_of_neg ht (stepNode_join _ _ _ _) fun hr => hn hr.proof_joinable
    rw [e]
    exact proof_faults_abort
  | detach ht hn =>
    refine ⟨_, ⟨_, ht, St.enabledT_detach _ _ _⟩, ?_⟩
    obtain ⟨g, e⟩ := proof_turn_of_neg ht (stepNode_detach _ _ _ _) hn
    rw [e]
    exact proof_faults_abort
  | acquire ht hn =>
    refine ⟨_, ⟨_, ht, St.enabledT_acquire_iff.2 (by rw [hn]; exact fun h => nomatch h)⟩, ?_⟩
    obtain ⟨g, e⟩ := proof_turn_of_neg ht (stepNode_acquire _ _ _ _)
      (by rw [hn]; exact fun h => nomatch h)
    rw [e]
    exact proof_faults_abort
  | release ht hn =>
    refine ⟨_, ⟨_, ht, St.enabledT_release _ _ _⟩, ?_⟩
    obtain ⟨g, e⟩ := proof_turn_of_neg ht (stepNode_release _ _ _ _) hn
    rw [e]
    exact proof_faults_abort
  | destroy ht hn =>
    refine ⟨_, ⟨_, ht, St.enabledT_destroy _ _ _⟩, ?_⟩
    obtain ⟨g, e⟩ := proof_turn_of_neg ht (stepNode_destroy _ _ _ _) hn
    rw [e]
    exact proof_faults_abort

end TurnRuns

section Body

variable {X : Type u} [Nominal 𝔸 X] {M : Machine 𝔸 S W} {σ σ' : St 𝔸 S X} {w w' : W}
  {B : Finset 𝔸}

theorem proof_pick_enabled {i : Thr 𝔸} {w₁ : W} {B₀ : Finset 𝔸}
    (h : M.withSched.ActStep ⟨.inr .pick, ⟨σ.enabled⟩⟩ w B₀ i w₁) :
    B₀ = ∅ ∧ w₁ = w ∧ ∃ t, σ.tree i = some t ∧ σ.EnabledT t := by
  obtain ⟨hi, rfl, rfl⟩ := proof_pick_step.1 h
  exact ⟨rfl, rfl, St.mem_enabled.1 hi⟩

theorem proof_act_pick {i : Thr 𝔸} (hi : σ.Enabled i) :
    M.withSched.ActStep ⟨.inr .pick, ⟨σ.enabled⟩⟩ w ∅ i w ∧
      Avoids (∅ : Finset 𝔸)
        (Tree.node (⟨.inr .pick, ⟨σ.enabled⟩⟩ : (schedSig 𝔸 S).Act) fun i => turn σ i) := by
  have hav := proof_avoids_body σ
  rw [proof_body_turn (St.proof_not_done_of_enabled hi)] at hav
  exact ⟨proof_pick_step.2 ⟨St.mem_enabled.2 hi, rfl, rfl⟩, hav⟩

theorem proof_body_exits_inl {x : X} :
    M.withSched.Exits (body σ) w B (Sum.inl x) w' ↔ σ.Done x ∧ B = ∅ ∧ w' = w := by
  constructor
  · intro h
    by_cases hd : ∃ y, σ.Done y
    · obtain ⟨y, hy⟩ := hd
      rw [body_done hy] at h
      obtain ⟨rfl, e, rfl⟩ := M.withSched.exits_ret_iff.1 h
      obtain rfl := Sum.inl.inj e
      exact ⟨hy, rfl, rfl⟩
    · rw [proof_body_turn hd] at h
      obtain ⟨B₀, i, w₁, B₁, hact, -, hex, rfl⟩ := proof_exits_node_iff.1 h
      obtain ⟨rfl, rfl, t, ht, hen⟩ := proof_pick_enabled hact
      obtain ⟨σ₁, e, -⟩ := proof_turn_exits ht hen hex
      cases e
  · rintro ⟨hx, rfl, rfl⟩
    rw [body_done hx]
    exact Exits.ret _ _

theorem proof_body_exits_inr (h : M.withSched.Exits (body σ) w B (Sum.inr σ') w')
    (hB : Disjoint B (supp σ)) : PoolStep M σ w B σ' w' := by
  by_cases hd : ∃ y, σ.Done y
  · obtain ⟨y, hy⟩ := hd
    rw [body_done hy] at h
    obtain ⟨-, e, -⟩ := M.withSched.exits_ret_iff.1 h
    cases e
  · rw [proof_body_turn hd] at h
    obtain ⟨B₀, i, w₁, B₁, hact, -, hex, rfl⟩ := proof_exits_node_iff.1 h
    obtain ⟨rfl, rfl, t, ht, hen⟩ := proof_pick_enabled hact
    obtain ⟨σ₁, e, hs⟩ := proof_turn_exits ht hen hex
    obtain rfl := Sum.inr.inj e
    rw [Finset.empty_union] at hB ⊢
    exact hs hB

theorem PoolStep.proof_exits_body (h : PoolStep M σ w B σ' w') :
    M.withSched.Exits (body σ) w B (Sum.inr σ') w' := by
  obtain ⟨i, hi, hex⟩ := h.proof_turn
  obtain ⟨hact, hav⟩ := proof_act_pick (M := M) (w := w) hi
  rw [proof_body_turn (St.proof_not_done_of_enabled hi)]
  have := proof_exits_node_iff.2 ⟨∅, i, w, B, hact, hav, hex, rfl⟩
  rwa [Finset.empty_union] at this

theorem proof_body_faults_iff : M.withSched.Faults (body σ) w ↔ PoolFault M σ w := by
  constructor
  · intro h
    by_cases hd : ∃ y, σ.Done y
    · obtain ⟨y, hy⟩ := hd
      rw [body_done hy] at h
      exact (M.withSched.not_faults_ret h).elim
    · rw [proof_body_turn hd] at h
      rcases proof_halts_node_iff.1 h with h0 | ⟨B₀, i, w₁, hact, -, hf⟩
      · cases h0
      · obtain ⟨rfl, rfl, t, ht, hen⟩ := proof_pick_enabled hact
        exact proof_turn_faults ht hen hf
  · intro h
    obtain ⟨i, hi, hf⟩ := h.proof_turn
    obtain ⟨hact, hav⟩ := proof_act_pick (M := M) (w := w) hi
    rw [proof_body_turn (St.proof_not_done_of_enabled hi)]
    exact proof_halts_node_iff.2 (Or.inr ⟨∅, i, w, hact, hav, hf⟩)

theorem proof_body_blocked_iff : M.withSched.Blocked (body σ) w ↔ PoolStuck M σ w := by
  constructor
  · intro h
    by_cases hd : ∃ y, σ.Done y
    · obtain ⟨y, hy⟩ := hd
      rw [body_done hy] at h
      exact (not_blocked_ret' h).elim
    · rw [proof_body_turn hd] at h
      rcases proof_halts_node_iff.1 h with h0 | ⟨B₀, i, w₁, hact, -, hb⟩
      · refine Or.inl ⟨hd, fun i hi => ?_⟩
        have h' : pickSet (𝔸 := 𝔸) ⟨σ.enabled⟩ w = ∅ := Option.some.inj h0
        have hmem : Res.mk ∅ (i, w) ∈ pickSet (𝔸 := 𝔸) ⟨σ.enabled⟩ w :=
          ⟨i, St.mem_enabled.2 hi, rfl⟩
        rw [h'] at hmem
        exact hmem
      · obtain ⟨rfl, rfl, t, ht, hen⟩ := proof_pick_enabled hact
        obtain ⟨k, v, κ, rfl, hs⟩ := proof_turn_blocked ht hen hb
        exact Or.inr ⟨i, k, v, κ, ht, hs⟩
  · rintro (⟨hd, hno⟩ | ⟨i, k, v, κ, ht, hs⟩)
    · rw [proof_body_turn hd]
      refine proof_halts_node_iff.2 (Or.inl ?_)
      show some (pickSet (𝔸 := 𝔸) ⟨σ.enabled⟩ w) = some ∅
      congr 1
      exact Set.eq_empty_of_forall_notMem fun o ⟨i, hi, _⟩ => hno i (St.mem_enabled.1 hi)
    · have hi : σ.Enabled i := ⟨_, ht, St.enabledT_base σ k v κ⟩
      obtain ⟨hact, hav⟩ := proof_act_pick (M := M) (w := w) hi
      rw [proof_body_turn (St.proof_not_done_of_enabled hi)]
      refine proof_halts_node_iff.2 (Or.inr ⟨∅, i, w, hact, hav, ?_⟩)
      rw [proof_turn_base ht]
      exact proof_blocked_node_ret.2 hs

theorem proof_body_diverges_iff : M.withSched.Diverges (body σ) w ↔ ∃ i, σ.tree i = some ⊥ := by
  constructor
  · intro h
    by_cases hd : ∃ y, σ.Done y
    · obtain ⟨y, hy⟩ := hd
      rw [body_done hy] at h
      exact (M.withSched.not_diverges_ret h).elim
    · rw [proof_body_turn hd] at h
      obtain ⟨B₀, i, w₁, hact, -, hdiv⟩ := proof_diverges_node_iff.1 h
      obtain ⟨rfl, rfl, t, ht, hen⟩ := proof_pick_enabled hact
      obtain rfl := proof_turn_diverges ht hen hdiv
      exact ⟨i, ht⟩
  · rintro ⟨i, ht⟩
    have hi : σ.Enabled i := ⟨_, ht, St.enabledT_bot σ⟩
    obtain ⟨hact, hav⟩ := proof_act_pick (M := M) (w := w) hi
    rw [proof_body_turn (St.proof_not_done_of_enabled hi)]
    refine proof_diverges_node_iff.2 ⟨∅, i, w, hact, hav, ?_⟩
    rw [proof_turn_bot ht]
    exact M.withSched.diverges_bot

end Body

section Adequacy

variable {X : Type u} [Nominal 𝔸 X] {M : Machine 𝔸 S W} {σ σ' : St 𝔸 S X} {w w' : W}
  {B : Finset 𝔸} {x : X}

theorem proof_exits_of_poolExits (h : PoolExits M σ w B x w') : M.withSched.Exits (run σ) w B x w' := by
  induction h with
  | done hx =>
    rw [run_done hx]
    exact Exits.ret _ _
  | step hs _ ih =>
    rw [run_eq]
    exact Exits.bind proof_resume_fs hs.proof_exits_body (Finset.disjoint_empty_right _) ih

theorem proof_poolExits_of_rounds {D : Finset 𝔸} {e : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X)}
    (h : M.withSched.RExitsS body D e w B x w') :
    ∀ σ : St 𝔸 S X, e = body σ → supp σ ⊆ D → PoolExits M σ w B x w' := by
  induction h with
  | done h hB =>
    rintro σ rfl -
    obtain ⟨hx, rfl, rfl⟩ := proof_body_exits_inl.1 h
    exact .done hx
  | next h hB hx _ ih =>
    rintro σ rfl hσ
    exact .step (proof_body_exits_inr h (hB.mono_right hσ)) (ih _ rfl hx)

theorem proof_poolExits_of_exitsAv {D : Finset 𝔸} (h : M.withSched.ExitsAv D (run σ) w B x w')
    (hD : supp σ ⊆ D) : PoolExits M σ w B x w' :=
  proof_poolExits_of_rounds
    (h.proof_roundsS proof_body_fs (body σ) (∅ ∪ supp σ) (Finset.empty_subset _) (Tree.dagger_fix body σ)
      (proof_body_fs.apply σ) (by rw [Finset.empty_union]; exact hD)) σ rfl hD

theorem proof_poolExits_of_exits (hE : M.Equivariant) (h : M.withSched.Exits (run σ) w B x w') :
    ∃ B₁ x₁ w₁, PoolExits M σ w B₁ x₁ w₁ ∧ Res.mk B (x, w') = Res.mk B₁ (x₁, w₁) := by
  obtain ⟨B₁, x₁, w₁, hav, heq⟩ := h.avoiding (withSched_equivariant hE) (supp σ)
  exact ⟨B₁, x₁, w₁, proof_poolExits_of_exitsAv hav (Finset.Subset.refl _), heq⟩

theorem proof_exitsTo_run_iff (hE : M.Equivariant) {o : Res 𝔸 (X × W)} :
    M.withSched.ExitsTo (run σ) w o ↔ ∃ B x w', PoolExits M σ w B x w' ∧ o = Res.mk B (x, w') := by
  constructor
  · rintro ⟨B, x, w', h, rfl⟩
    obtain ⟨B₁, x₁, w₁, hp, heq⟩ := proof_poolExits_of_exits hE h
    exact ⟨B₁, x₁, w₁, hp, heq⟩
  · rintro ⟨B, x, w', h, rfl⟩
    exact ⟨B, x, w', proof_exits_of_poolExits h, rfl⟩

theorem proof_poolReaches_of_rounds {P : (schedSig 𝔸 S).Act → W → Prop} {D : Finset 𝔸}
    {e : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X)} (h : M.withSched.RHaltsS P body D e w) :
    ∀ σ : St 𝔸 S X, e = body σ → supp σ ⊆ D →
      ∃ σ' w', PoolReaches M σ w σ' w' ∧ M.withSched.Halts P (body σ') w' := by
  induction h with
  | here h =>
    rintro σ rfl -
    exact ⟨σ, _, .refl _ _, h⟩
  | next h hB hx _ ih =>
    rintro σ rfl hσ
    obtain ⟨σ', w', hr, hh⟩ := ih _ rfl hx
    exact ⟨σ', w', .step (proof_body_exits_inr h (hB.mono_right hσ)) hr, hh⟩

theorem proof_halts_of_poolReaches (hE : M.Equivariant) {P : (schedSig 𝔸 S).Act → W → Prop}
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w))
    (hr : PoolReaches M σ w σ' w') (h : M.withSched.Halts P (body σ') w') :
    M.withSched.Halts P (run σ) w := by
  induction hr with
  | refl σ w =>
    rw [run_eq]
    exact Halts.bind_left (withSched_equivariant hE) hP proof_resume_fs h
  | step hs _ ih =>
    rw [run_eq]
    exact Halts.bind_right proof_resume_fs hs.proof_exits_body (Finset.disjoint_empty_right _) (ih h)

theorem proof_poolDiverges_of_diverges (hE : M.Equivariant) (h : M.withSched.Diverges (run σ) w) :
    PoolDiverges M σ w := by
  refine ⟨fun σ w => M.withSched.Diverges (run σ) w, h, fun σ w h => ?_⟩
  replace h : M.withSched.Diverges (run σ) w := h
  rw [run_eq] at h
  rcases Diverges.of_bind (withSched_equivariant hE) (proof_body_fs.apply σ) h (supp σ) with
    h1 | ⟨B, z, w', hex, hB, hdiv⟩
  · exact Or.inl (proof_body_diverges_iff.1 h1)
  · cases z with
    | inl y => exact (M.withSched.not_diverges_ret hdiv).elim
    | inr σ' => exact Or.inr ⟨B, σ', w', proof_body_exits_inr hex hB, hdiv⟩

theorem proof_diverges_of_poolDiverges (hE : M.Equivariant) (h : PoolDiverges M σ w) :
    M.withSched.Diverges (run σ) w := by
  obtain ⟨𝓓, h0, hstep⟩ := h
  refine LoopDiverges.diverges (withSched_equivariant hE) proof_body_fs (Finset.Subset.refl _)
    ⟨𝓓, h0, fun σ w h => ?_⟩
  rcases hstep σ w h with hb | ⟨B, σ', w', hs, hd⟩
  · exact Or.inl (proof_body_diverges_iff.2 hb)
  · exact Or.inr ⟨B, σ', w', hs.proof_exits_body, Finset.disjoint_empty_right _, hd⟩

end Adequacy

end Machine

end SSA
