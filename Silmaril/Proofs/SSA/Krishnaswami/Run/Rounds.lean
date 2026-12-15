module

public import Silmaril.SSA.Krishnaswami.Run.Rounds.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Rounds.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

open scoped Pointwise

theorem proof_fixes_inv {𝔸 : Type*} {s : Set 𝔸} {π : FinPerm 𝔸} (h : ∀ a ∈ s, π a = a) :
    ∀ a ∈ s, π⁻¹ a = a := fun a ha => by
  have := h a ha
  conv_lhs => rw [← this]
  exact FinPerm.inv_apply_self π a

section Dagger

variable {𝔸 : Type*} {S : ActSig.{u}} [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)]
  [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)] {X Y : Type u} [MulAction (FinPerm 𝔸) X]
  [MulAction (FinPerm 𝔸) Y]

theorem FunSupports.proof_dagger_le {s : Set 𝔸} {c : X → Tree S.R (Y ⊕ X)} (hc : FunSupports s c)
    {π : FinPerm 𝔸} (hπ : ∀ a ∈ s, π a = a) (x : X) :
    π • Tree.dagger c x ≤ Tree.dagger c (π • x) := by
  have hpre : ∀ x, Tree.dagF c (fun x => π⁻¹ • Tree.dagger c (π • x)) x =
      π⁻¹ • Tree.dagger c (π • x) := by
    intro x
    rw [Tree.dagger_fix c (π • x), Tree.smul_bind, ← hc π hπ x, inv_smul_smul]
    unfold Tree.dagF
    congr 1
    funext z
    cases z <;> simp [Tree.smul_ret]
  have h := Tree.dagger_le c (φ := fun x => π⁻¹ • Tree.dagger c (π • x))
    (fun x => le_of_eq (hpre x)) x
  have := Tree.smul_mono π h
  rwa [smul_inv_smul] at this

theorem FunSupports.proof_dagger {s : Set 𝔸} {c : X → Tree S.R (Y ⊕ X)} (hc : FunSupports s c) :
    FunSupports s (Tree.dagger c) := fun π hπ x => by
  refine le_antisymm (hc.proof_dagger_le hπ x) ?_
  have := hc.proof_dagger_le (proof_fixes_inv hπ) (π • x)
  rw [inv_smul_smul] at this
  have := Tree.smul_mono π this
  rwa [smul_inv_smul] at this

theorem FunSupports.proof_resume {s : Set 𝔸} {c : X → Tree S.R (Y ⊕ X)} (hc : FunSupports s c) :
    FunSupports s (Sum.elim Tree.ret (Tree.dagger c)) := fun π hπ z => by
  cases z with
  | inl y => simp [Tree.smul_ret]
  | inr x => exact hc.proof_dagger π hπ x

end Dagger

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M} {c : X → Tree S.R (Y ⊕ X)} {sc D : Finset 𝔸}

local notation "res" e:max => Tree.bind e (Sum.elim Tree.ret (Tree.dagger c))

theorem Exits.proof_inv {Z : Type u} [Nominal 𝔸 Z] {e : Tree S.R Z} {w w' : W} {B : Finset 𝔸} {z : Z}
    (h : M.Exits e w B z w') : (e = Tree.ret z ∧ B = ∅ ∧ w' = w) ∨
      ∃ B₀ e₁ w₁ B₁, M.Step e w B₀ e₁ w₁ ∧ M.Exits e₁ w₁ B₁ z w' ∧ B = B₀ ∪ B₁ := by
  cases h with
  | ret => exact Or.inl ⟨rfl, rfl, rfl⟩
  | step hs h => exact Or.inr ⟨_, _, _, _, hs, h, rfl⟩

theorem proof_silent_supp (hcs : FunSupports (↑sc : Set 𝔸) c) {x x' : X} (hs : Tree.Silent c x x')
    (hx : supp x ⊆ D) (hD : sc ⊆ D) : supp x' ⊆ D := by
  induction hs with
  | refl => exact hx
  | @step x x₁ x' h1 _ ih =>
    have hsup := hcs.apply x
    rw [h1] at hsup
    exact ih ((supp_subset_of_supports_ret_inr hsup).trans (Finset.union_subset hD hx))

theorem proof_res_normal (hcs : FunSupports (↑sc : Set 𝔸) c) (hD : sc ⊆ D) {t : Tree S.R Y}
    (hne : t ≠ ⊥) {G : Tree S.R (Y ⊕ X) → Prop}
    (hG : ∀ x' x'', Tree.Silent c x' x'' → G (c x'') → G (Tree.ret (Sum.inr x')))
    (hcore : ∀ (e : Tree S.R (Y ⊕ X)) (s : Finset 𝔸), t = res e → Supports (↑s : Set 𝔸) e →
      s ⊆ D → (∀ x', e ≠ Tree.ret (Sum.inr x')) → G e)
    (e : Tree S.R (Y ⊕ X)) (s : Finset 𝔸) (he : t = res e) (hs : Supports (↑s : Set 𝔸) e)
    (hsD : s ⊆ D) : G e := by
  by_cases hx : ∃ x', e = Tree.ret (Sum.inr x')
  · obtain ⟨x', rfl⟩ := hx
    have hres : t = Tree.dagger c x' := he.trans (Tree.ret_bind _ _)
    have hne' : Tree.dagger c x' ≠ ⊥ := by rw [← hres]; exact hne
    obtain ⟨x'', hsil, hterm, heq⟩ := Tree.dagger_ne_bot hne'
    have hx'' := proof_silent_supp hcs hsil ((supp_subset_of_supports_ret_inr hs).trans hsD) hD
    exact hG x' x'' hsil (hcore (c x'') (sc ∪ supp x'') (by rw [hres, heq, Tree.dagger_fix])
      (hcs.apply x'') (Finset.union_subset hD hx'') hterm)
  · exact hcore e s he hs hsD fun x' h => hx ⟨x', h⟩

theorem RExits.proof_step {e e₁ : Tree S.R (Y ⊕ X)} {w w₁ w' : W} {B₀ B : Finset 𝔸} {y : Y}
    (hs : M.Step e w B₀ e₁ w₁) (hB₀ : Disjoint B₀ D) (h : M.RExits c D e₁ w₁ B y w') :
    M.RExits c D e w (B₀ ∪ B) y w' := by
  cases h with
  | done h hB => exact .done (Exits.step hs h) (Finset.disjoint_union_left.2 ⟨hB₀, hB⟩)
  | next h hB hr =>
    rw [← Finset.union_assoc]
    exact .next (Exits.step hs h) (Finset.disjoint_union_left.2 ⟨hB₀, hB⟩) hr

theorem RExitsG.proof_mono {D D' : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸} {y : Y}
    (h : M.RExitsG c D e w B y w') (hD : D' ⊆ D) : M.RExitsG c D' e w B y w' := by
  induction h generalizing D' with
  | done h hB => exact .done h (hB.mono_right hD)
  | next h hB _ ih => exact .next h (hB.mono_right hD) (ih (Finset.union_subset_union_left hD))

theorem RExitsG.proof_disjoint {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸}
    {y : Y} (h : M.RExitsG c D e w B y w') : Disjoint B D := by
  induction h with
  | done h hB => exact hB
  | next h hB _ ih =>
    exact Finset.disjoint_union_left.2 ⟨hB, ih.mono_right Finset.subset_union_left⟩

theorem RExitsG.proof_step {D : Finset 𝔸} {e e₁ : Tree S.R (Y ⊕ X)} {w w₁ w' : W}
    {B₀ B : Finset 𝔸} {y : Y} (hs : M.Step e w B₀ e₁ w₁) (hB₀ : Disjoint B₀ D)
    (h : M.RExitsG c (D ∪ B₀) e₁ w₁ B y w') : M.RExitsG c D e w (B₀ ∪ B) y w' := by
  cases h with
  | done h hB =>
    exact .done (Exits.step hs h)
      (Finset.disjoint_union_left.2 ⟨hB₀, hB.mono_right Finset.subset_union_left⟩)
  | next h hB hr =>
    rw [← Finset.union_assoc]
    refine .next (Exits.step hs h)
      (Finset.disjoint_union_left.2 ⟨hB₀, hB.mono_right Finset.subset_union_left⟩) ?_
    rwa [Finset.union_assoc] at hr

theorem RExitsG.proof_ret_inr {D : Finset 𝔸} {x' : X} {w w' : W} {B : Finset 𝔸} {y : Y}
    (h : M.RExitsG c D (c x') w B y w') : M.RExitsG c D (Tree.ret (Sum.inr x')) w B y w' := by
  have := RExitsG.next (Exits.ret (Sum.inr x') w) (Finset.disjoint_empty_left D)
    (by rwa [Finset.union_empty])
  rwa [Finset.empty_union] at this

theorem RExitsG.proof_silent {D : Finset 𝔸} {x x' : X} {w w' : W} {B : Finset 𝔸} {y : Y}
    (hs : Tree.Silent c x x') (h : M.RExitsG c D (c x') w B y w') :
    M.RExitsG c D (c x) w B y w' := by
  induction hs with
  | refl => exact h
  | step h1 _ ih => rw [h1]; exact (ih h).proof_ret_inr

theorem ExitsAv.proof_rounds (hcs : FunSupports (↑sc : Set 𝔸) c)
    {D : Finset 𝔸} {t : Tree S.R Y} {w w' : W} {B : Finset 𝔸} {y : Y}
    (h : M.ExitsAv D t w B y w') :
    ∀ (e : Tree S.R (Y ⊕ X)) (s : Finset 𝔸), sc ⊆ D → t = res e → Supports (↑s : Set 𝔸) e →
      s ⊆ D → M.RExitsG c D e w B y w' := by
  induction h with
  | ret D y w =>
    intro e s hD
    refine proof_res_normal (t := Tree.ret y) (G := fun e => M.RExitsG c D e w ∅ y w) hcs hD
      (fun h => Tree.bot_ne_ret y h.symm)
      (fun x' x'' hsil h => (RExitsG.proof_silent hsil h).proof_ret_inr) ?_ e s
    intro e s he _ _ hterm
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
    intro e s hD
    refine proof_res_normal (t := t) (G := fun e => M.RExitsG c D e w (B₀ ∪ B') y w'') hcs hD
      (by rintro rfl; exact M.not_step_bot hstep.step)
      (fun x' x'' hsil h => (RExitsG.proof_silent hsil h).proof_ret_inr) ?_ e s
    intro e s he hs hsD hterm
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
      have := ih (κ b) _ (hD.trans hsub) rfl (hstep'.supports hs)
        (Finset.union_subset_union (hsD.trans Finset.subset_union_left) (Finset.Subset.refl _))
      exact RExitsG.proof_step hstep'.step hdis (this.proof_mono (Finset.union_subset hsub
        (hstep'.subset.trans Finset.subset_union_right)))

theorem RExits.proof_exits (hcs : FunSupports (↑sc : Set 𝔸) c)
    (hD : sc ⊆ D) {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸} {y : Y}
    (h : M.RExits c D e w B y w') :
    ∃ Bs ys ws, M.Exits (res e) w Bs ys ws ∧ Res.mk B (y, w') = Res.mk Bs (ys, ws) := by
  have hd := hcs.proof_resume
  induction h with
  | @done e w w' B y h hB =>
    have h1 := h.bind hd (hB.mono_right hD) (Exits.ret y w')
    rw [Finset.union_empty] at h1
    exact ⟨_, _, _, h1, rfl⟩
  | @next e w w₁ w' B B' x' y h hB _ ih =>
    obtain ⟨B₂, y₂, w₂, h2, heq⟩ := ih
    rw [← Tree.dagger_fix] at h2
    exact ⟨_, _, _, h.bind hd (hB.mono_right hD) h2, by rw [← Res.nu_mk, heq, Res.nu_mk]⟩

variable {P : S.Act → W → Prop}

theorem RHalts.proof_mono {D' : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {w : W}
    (h : M.RHalts P c D e w) (hD : D' ⊆ D) : M.RHalts P c D' e w := by
  induction h with
  | here h => exact .here h
  | next h hB _ ih => exact .next h (hB.mono_right hD) ih

theorem RHalts.proof_step {e e₁ : Tree S.R (Y ⊕ X)} {w w₁ : W} {B₀ : Finset 𝔸}
    (hs : M.Step e w B₀ e₁ w₁) (hB₀ : Disjoint B₀ D) (h : M.RHalts P c D e₁ w₁) :
    M.RHalts P c D e w := by
  cases h with
  | here h => exact .here (Halts.step hs h)
  | next h hB hr => exact .next (Exits.step hs h) (Finset.disjoint_union_left.2 ⟨hB₀, hB⟩) hr

theorem RHalts.proof_ret_inr {x' : X} {w : W} (h : M.RHalts P c D (c x') w) :
    M.RHalts P c D (Tree.ret (Sum.inr x')) w :=
  RHalts.next (Exits.ret (Sum.inr x') w) (Finset.disjoint_empty_left D) h

theorem RHalts.proof_silent {x x' : X} {w : W} (hs : Tree.Silent c x x')
    (h : M.RHalts P c D (c x') w) : M.RHalts P c D (c x) w := by
  induction hs with
  | refl => exact h
  | step h1 _ ih => rw [h1]; exact (ih h).proof_ret_inr

theorem ReachesAv.proof_rounds (hcs : FunSupports (↑sc : Set 𝔸) c)
    {D : Finset 𝔸} {t t'' : Tree S.R Y} {w w'' : W} {a : S.Act} {κ'' : S.R a → Tree S.R Y}
    (h : M.ReachesAv D t w t'' w'') (ht'' : t'' = Tree.node a κ'') (hP : P a w'') :
    ∀ (e : Tree S.R (Y ⊕ X)) (s : Finset 𝔸), sc ⊆ D → t = res e → Supports (↑s : Set 𝔸) e →
      s ⊆ D → M.RHalts P c D e w := by
  induction h with
  | refl D t w =>
    intro e s hD
    subst ht''
    refine proof_res_normal (t := Tree.node a κ'') (G := fun e => M.RHalts P c D e w) hcs hD
      (fun h => Tree.bot_ne_node a κ'' h.symm)
      (fun x' x'' hsil h => (RHalts.proof_silent hsil h).proof_ret_inr) ?_ e s
    intro e s he _ _ hterm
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
    intro e s hD
    refine proof_res_normal (t := t) (G := fun e => M.RHalts P c D e w) hcs hD
      (by rintro rfl; exact M.not_step_bot hstep.step)
      (fun x' x'' hsil h => (RHalts.proof_silent hsil h).proof_ret_inr) ?_ e s
    intro e s he hs hsD hterm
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
      have := ih ht'' hP (κ b) _ (hD.trans hsub) rfl (hstep'.supports hs)
        (Finset.union_subset_union (hsD.trans Finset.subset_union_left) (Finset.Subset.refl _))
      exact RHalts.proof_step hstep'.step hdis (this.proof_mono hsub)

theorem RHalts.proof_halts (hE : M.Equivariant)
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w))
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hD : sc ⊆ D) {e : Tree S.R (Y ⊕ X)} {w : W}
    (h : M.RHalts P c D e w) : M.Halts P (res e) w := by
  have hd := hcs.proof_resume
  induction h with
  | here h => exact Halts.bind_left hE hP hd h
  | next h hB _ ih =>
    rw [← Tree.dagger_fix] at ih
    exact Halts.bind_right hd h (hB.mono_right hD) ih

theorem LoopDiverges.proof_unfold {x : X} {w : W} (h : M.LoopDiverges c D x w) :
    M.RDiverges c D (c x) w := by
  obtain ⟨𝓓, h, hstep⟩ := h
  rcases hstep x w h with h1 | ⟨B, x', w', hex, hB, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨B, x', w', hex, hB, 𝓓, h2, hstep⟩

theorem Diverges.proof_rounds (hE : M.Equivariant)
    (hcs : FunSupports (↑sc : Set 𝔸) c) {x : X} {w : W} (h : M.Diverges (Tree.dagger c x) w)
    (D : Finset 𝔸) : M.LoopDiverges c D x w :=
  ⟨fun x w => M.Diverges (Tree.dagger c x) w, h, fun x w h => by
    replace h : M.Diverges (Tree.dagger c x) w := h
    rw [Tree.dagger_fix] at h
    rcases Diverges.of_bind hE (hcs.apply x) h D with h1 | ⟨B, z, w', hex, hB, hdiv⟩
    · exact Or.inl h1
    · cases z with
      | inl y => exact (M.not_diverges_ret hdiv).elim
      | inr x' => exact Or.inr ⟨B, x', w', hex, hB, hdiv⟩⟩

theorem RDiverges.proof_of_ret_inr {x' : X} {w : W}
    (h : M.RDiverges c D (Tree.ret (Sum.inr x')) w) : M.LoopDiverges c D x' w := by
  rcases h with h | ⟨B, x'', w', hex, _, h⟩
  · exact (M.not_diverges_ret h).elim
  · obtain ⟨-, h1, rfl⟩ := M.exits_ret_iff.1 hex
    obtain rfl := Sum.inr.inj h1
    exact h

theorem LoopDiverges.proof_silent {x x' : X} {w : W} (hs : Tree.Silent c x x')
    (h : M.LoopDiverges c D x w) : M.LoopDiverges c D x' w := by
  induction hs with
  | refl => exact h
  | step h1 _ ih =>
    apply ih
    have := h.proof_unfold
    rw [h1] at this
    exact RDiverges.proof_of_ret_inr this

theorem RDiverges.proof_progress (hE : M.Equivariant) (hcs : FunSupports (↑sc : Set 𝔸) c)
    (hD : sc ⊆ D) {e : Tree S.R (Y ⊕ X)} {w : W} (h : M.RDiverges c D e w)
    (hterm : ∀ x', e ≠ Tree.ret (Sum.inr x')) :
    res e = ⊥ ∨ ∃ B e' w', M.Step (res e) w B (res e') w' ∧ M.RDiverges c D e' w' := by
  have hd := hcs.proof_resume
  rcases h with h | ⟨B, x', w', hex, hB, hl⟩
  · rcases h.unfold with rfl | ⟨B, e', w', hs, hdiv⟩
    · exact Or.inl (Tree.bot_bind _)
    · obtain ⟨ρ, hs', hρ⟩ := hs.rename hE sc
      exact Or.inr ⟨_, _, _, hs'.bind hd hρ, Or.inl (hdiv.smul hE ρ)⟩
  · rcases hex.proof_inv with ⟨rfl, -, -⟩ | ⟨B₀, e₁, w₁, B₁, hs, hex₁, rfl⟩
    · exact (hterm x' rfl).elim
    · rw [Finset.disjoint_union_left] at hB
      exact Or.inr ⟨_, _, _, hs.bind hd (hB.1.mono_right hD), Or.inr ⟨B₁, x', w', hex₁, hB.2, hl⟩⟩

theorem LoopDiverges.proof_diverges (hE : M.Equivariant) (hcs : FunSupports (↑sc : Set 𝔸) c)
    (hD : sc ⊆ D) {x : X} {w : W} (h : M.LoopDiverges c D x w) :
    M.Diverges (Tree.dagger c x) w := by
  refine ⟨fun (t : Tree S.R Y) (w : W) =>
      ∃ e : Tree S.R (Y ⊕ X), t = res e ∧ M.RDiverges c D e w,
    ⟨c x, Tree.dagger_fix c x, h.proof_unfold⟩, ?_⟩
  rintro t w ⟨e, rfl, he⟩
  by_cases hx : ∃ x', e = Tree.ret (Sum.inr x')
  · obtain ⟨x', rfl⟩ := hx
    have hl := RDiverges.proof_of_ret_inr he
    by_cases hbot : Tree.dagger c x' = ⊥
    · left
      rw [Tree.ret_bind]
      exact hbot
    · obtain ⟨x'', hsil, hterm, heq⟩ := Tree.dagger_ne_bot hbot
      have hr : res (Tree.ret (Sum.inr x')) = res (c x'') := by
        rw [Tree.ret_bind]
        exact heq.trans (Tree.dagger_fix c x'')
      rw [hr]
      rcases RDiverges.proof_progress hE hcs hD (hl.proof_silent hsil).proof_unfold hterm with
        h0 | ⟨B, e', w', hs, hr'⟩
      · exact Or.inl h0
      · exact Or.inr ⟨B, _, w', hs, e', rfl, hr'⟩
  · rcases RDiverges.proof_progress hE hcs hD he (fun x' h => hx ⟨x', h⟩) with
      h0 | ⟨B, e', w', hs, hr'⟩
    · exact Or.inl h0
    · exact Or.inr ⟨B, _, w', hs, e', rfl, hr'⟩

end Machine

end SSA
