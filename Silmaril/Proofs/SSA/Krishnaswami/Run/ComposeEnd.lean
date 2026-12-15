module

public import Silmaril.SSA.Krishnaswami.Run.ComposeEnd.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/ComposeEnd.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

theorem StepN.proof_rename (hE : M.Equivariant) {c c' : Tree S.R X} {w w' : W} {B N : Finset 𝔸}
    (hs : M.StepN c w B N c' w') (D : Finset 𝔸) :
    ∃ ρ : FinPerm 𝔸, M.StepN c w (B.map ρ.toEmbedding) (N.map ρ.toEmbedding) (ρ • c') (ρ • w') ∧
      Disjoint (B.map ρ.toEmbedding) D := by
  obtain ⟨s, hsup, hBs⟩ := hs.step.avoids
  obtain ⟨ρ, hρfix, hρD⟩ := exists_fresh_perm B (s ∪ supp w) D
    (Finset.disjoint_union_right.2 ⟨hBs, hs.step.disjoint⟩)
  have hρc : ρ • c = c := hsup ρ fun a ha => hρfix a (by simp [Finset.mem_coe.1 ha])
  have hρw : ρ • w = w := smul_eq_of_fixes_supp fun a ha => hρfix a (by simp [ha])
  have hs' := hs.smul hE ρ
  rw [hρc, hρw] at hs'
  exact ⟨ρ, hs', hρD⟩

theorem Step.proof_rename (hE : M.Equivariant) {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸}
    (hs : M.Step c w B c' w') (D : Finset 𝔸) :
    ∃ ρ : FinPerm 𝔸, M.Step c w (B.map ρ.toEmbedding) (ρ • c') (ρ • w') ∧
      Disjoint (B.map ρ.toEmbedding) D := by
  obtain ⟨N, hs⟩ := hs.stepN
  obtain ⟨ρ, h, hd⟩ := hs.proof_rename hE D
  exact ⟨ρ, h.step, hd⟩

theorem ReachesAv.proof_reaches {D : Finset 𝔸} {c c' : Tree S.R X} {w w' : W}
    (h : M.ReachesAv D c w c' w') : M.Reaches c w c' w' := by
  induction h with
  | refl D c w => exact Reaches.refl c w
  | step hs _ _ ih => exact Reaches.step hs.step ih

theorem ReachesAv.proof_smul (hM : M.Equivariant) {D : Finset 𝔸} {c c' : Tree S.R X} {w w' : W}
    (h : M.ReachesAv D c w c' w') (π : FinPerm 𝔸) :
    M.ReachesAv (D.map π.toEmbedding) (π • c) (π • w) (π • c') (π • w') := by
  induction h with
  | refl D c w => exact ReachesAv.refl _ _ _
  | @step D c c' c'' w w' w'' B N hs hd _ ih =>
    refine ReachesAv.step (hs.smul hM π) ((Finset.disjoint_map _).2 hd) ?_
    have e : D.map π.toEmbedding ∪ supp (π • w) ∪ N.map π.toEmbedding =
        (D ∪ supp w ∪ N).map π.toEmbedding := by
      ext a
      simp only [Finset.mem_union, FinPerm.mem_map, mem_supp_smul]
    rw [e]
    exact ih

theorem Reaches.proof_avoiding (hE : M.Equivariant) {c c' : Tree S.R X} {w w' : W}
    (h : M.Reaches c w c' w') (D : Finset 𝔸) :
    ∃ π : FinPerm 𝔸, M.ReachesAv D c w (π • c') (π • w') := by
  induction h generalizing D with
  | refl c w => exact ⟨1, by rw [one_smul, one_smul]; exact ReachesAv.refl D c w⟩
  | @step c c₁ c' w w₁ w' B hs _ ih =>
    obtain ⟨N, hs⟩ := hs.stepN
    obtain ⟨ρ, hs', hρD⟩ := hs.proof_rename hE D
    obtain ⟨π, hav⟩ := ih ((D ∪ supp w ∪ N.map ρ.toEmbedding).map ρ⁻¹.toEmbedding)
    have hav' := hav.proof_smul hE ρ
    rw [FinPerm.map_inv_map] at hav'
    refine ⟨ρ * π, ?_⟩
    rw [mul_smul, mul_smul]
    exact ReachesAv.step hs' hρD hav'

theorem Halts.proof_step {P : S.Act → W → Prop} {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸}
    (hs : M.Step c w B c' w') (h : M.Halts P c' w') : M.Halts P c w := by
  obtain ⟨c'', w'', a, κ, hr, he, hP⟩ := h
  exact ⟨c'', w'', a, κ, Reaches.step hs hr, he, hP⟩

theorem Halts.proof_avoiding (hE : M.Equivariant) {P : S.Act → W → Prop}
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w)) {c : Tree S.R X} {w : W}
    (h : M.Halts P c w) (D : Finset 𝔸) :
    ∃ c' w' a κ, M.ReachesAv D c w c' w' ∧ c' = Tree.node a κ ∧ P a w' := by
  obtain ⟨c', w', a, κ, hr, rfl, hPa⟩ := h
  obtain ⟨π, hav⟩ := hr.proof_avoiding hE D
  exact ⟨_, _, π • a, _, hav, Tree.smul_node π a κ, hP π a w' hPa⟩

theorem Diverges.proof_unfold {c : Tree S.R X} {w : W} (h : M.Diverges c w) :
    c = ⊥ ∨ ∃ B c' w', M.Step c w B c' w' ∧ M.Diverges c' w' := by
  obtain ⟨D, hD, hstep⟩ := h
  rcases hstep c w hD with h0 | ⟨B, c', w', hs, hD'⟩
  · exact Or.inl h0
  · exact Or.inr ⟨B, c', w', hs, D, hD', hstep⟩

theorem Diverges.proof_step {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸}
    (hs : M.Step c w B c' w') (h : M.Diverges c' w') : M.Diverges c w := by
  refine ⟨fun e v => M.Diverges e v ∨ (e = c ∧ v = w), Or.inr ⟨rfl, rfl⟩, ?_⟩
  rintro e v (hd | ⟨rfl, rfl⟩)
  · rcases hd.proof_unfold with h0 | ⟨B', e', v', hs', hd'⟩
    · exact Or.inl h0
    · exact Or.inr ⟨B', e', v', hs', Or.inl hd'⟩
  · exact Or.inr ⟨B, c', w', hs, Or.inl h⟩

theorem ReachesAv.proof_bind {sd D : Finset 𝔸} {d : X → Tree S.R Y}
    (hd : FunSupports (↑sd : Set 𝔸) d) {c c' : Tree S.R X} {w w' : W}
    (h : M.ReachesAv D c w c' w') (hD : sd ⊆ D) :
    M.Reaches (Tree.bind c d) w (Tree.bind c' d) w' := by
  induction h with
  | refl D c w => exact Reaches.refl _ _
  | step hs hdis _ ih =>
    exact Reaches.step (hs.step.bind hd (hdis.mono_right hD))
      (ih (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left)))

theorem Halts.proof_bind_right {P : S.Act → W → Prop} {sd : Finset 𝔸} {d : X → Tree S.R Y}
    (hd : FunSupports (↑sd : Set 𝔸) d) {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.Exits c w B x w') (hB : Disjoint B sd) (h' : M.Halts P (d x) w') :
    M.Halts P (Tree.bind c d) w := by
  induction h with
  | ret x w => rw [Tree.ret_bind]; exact h'
  | step hs _ ih =>
    rw [Finset.disjoint_union_left] at hB
    exact Halts.proof_step (hs.bind hd hB.1) (ih hB.2 h')

theorem ReachesAv.proof_halts_of_bind {P : S.Act → W → Prop} {d : X → Tree S.R Y}
    {D s : Finset 𝔸} {c : Tree S.R X} {w w'' : W} {e'' : Tree S.R Y} {a : S.Act}
    {κ' : S.R a → Tree S.R Y} (h : M.ReachesAv D (Tree.bind c d) w e'' w'')
    (he'' : e'' = Tree.node a κ') (hP : P a w'') (hs : Supports (↑s : Set 𝔸) c) (hsD : s ⊆ D) :
    M.Halts P c w ∨ ∃ B₁ x w', M.Exits c w B₁ x w' ∧ Disjoint B₁ D ∧ M.Halts P (d x) w' := by
  generalize he : Tree.bind c d = e at h
  induction h generalizing c s with
  | refl D e w =>
    subst he''
    rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a₀, κ, rfl⟩
    · rw [Tree.bot_bind] at he
      exact (Tree.bot_ne_node a κ' he).elim
    · rw [Tree.ret_bind] at he
      exact Or.inr ⟨∅, x, w, Exits.ret x w, Finset.disjoint_empty_left _,
        _, w, a, κ', Reaches.refl _ _, he, hP⟩
    · rw [Tree.bind_node] at he
      obtain rfl := Tree.node_act_inj he
      exact Or.inl ⟨_, w, a₀, κ, Reaches.refl _ _, rfl, hP⟩
  | @step D e e₁ e'' w w₁ w'' B₀ N hstep hdis hrest ih =>
    subst he
    rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a₀, κ, rfl⟩
    · rw [Tree.bot_bind] at hstep
      exact (M.not_step_bot hstep.step).elim
    · rw [Tree.ret_bind] at hstep
      exact Or.inr ⟨∅, x, w, Exits.ret x w, Finset.disjoint_empty_left _,
        Halts.proof_step hstep.step ⟨_, _, a, κ', hrest.proof_reaches, he'', hP⟩⟩
    · obtain ⟨b, rfl, hstep'⟩ := hstep.of_bind_node hs (hdis.mono_right hsD)
      rcases ih he'' hP (hstep'.supports hs)
        (Finset.union_subset_union (hsD.trans Finset.subset_union_left)
          (Finset.Subset.refl _)) rfl with
        hh | ⟨B₁, x, w', h1, hd1, h2⟩
      · exact Or.inl (Halts.proof_step hstep'.step hh)
      · refine Or.inr ⟨B₀ ∪ B₁, x, w', Exits.step hstep'.step h1, ?_, h2⟩
        exact Finset.disjoint_union_left.2
          ⟨hdis, hd1.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)⟩

theorem Halts.proof_of_bind (hE : M.Equivariant) {P : S.Act → W → Prop}
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w)) {d : X → Tree S.R Y}
    {s : Finset 𝔸} {c : Tree S.R X} (hs : Supports (↑s : Set 𝔸) c) {w : W}
    (h : M.Halts P (Tree.bind c d) w) (D : Finset 𝔸) :
    M.Halts P c w ∨ ∃ B₁ x w', M.Exits c w B₁ x w' ∧ Disjoint B₁ D ∧ M.Halts P (d x) w' := by
  obtain ⟨e'', w'', a, κ', hav, he'', hPa⟩ := h.proof_avoiding hE hP (D ∪ s)
  rcases hav.proof_halts_of_bind he'' hPa hs Finset.subset_union_right with
    hh | ⟨B₁, x, w', h1, hd1, h2⟩
  · exact Or.inl hh
  · exact Or.inr ⟨B₁, x, w', h1, hd1.mono_right Finset.subset_union_left, h2⟩

theorem Diverges.proof_bind_left (hE : M.Equivariant) {sd : Finset 𝔸} {d : X → Tree S.R Y}
    (hd : FunSupports (↑sd : Set 𝔸) d) {c : Tree S.R X} {w : W} (h : M.Diverges c w) :
    M.Diverges (Tree.bind c d) w := by
  refine ⟨fun e v => ∃ c, e = Tree.bind c d ∧ M.Diverges c v, ⟨c, rfl, h⟩, ?_⟩
  rintro e v ⟨c, rfl, hc⟩
  rcases hc.proof_unfold with rfl | ⟨B, c', w', hs, hc'⟩
  · exact Or.inl (Tree.bot_bind d)
  · obtain ⟨ρ, hs', hρ⟩ := hs.proof_rename hE sd
    exact Or.inr ⟨_, _, _, hs'.bind hd hρ, ρ • c', rfl, hc'.smul hE ρ⟩

theorem Diverges.proof_bind_right {sd : Finset 𝔸} {d : X → Tree S.R Y}
    (hd : FunSupports (↑sd : Set 𝔸) d) {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.Exits c w B x w') (hB : Disjoint B sd) (h' : M.Diverges (d x) w') :
    M.Diverges (Tree.bind c d) w := by
  induction h with
  | ret x w => rw [Tree.ret_bind]; exact h'
  | step hs _ ih =>
    rw [Finset.disjoint_union_left] at hB
    exact Diverges.proof_step (hs.bind hd hB.1) (ih hB.2 h')

theorem Diverges.proof_of_bind (hE : M.Equivariant) {d : X → Tree S.R Y}
    {s : Finset 𝔸} {c : Tree S.R X} (hs : Supports (↑s : Set 𝔸) c) {w : W}
    (h : M.Diverges (Tree.bind c d) w) (D : Finset 𝔸) :
    M.Diverges c w ∨ ∃ B₁ x w', M.Exits c w B₁ x w' ∧ Disjoint B₁ D ∧ M.Diverges (d x) w' := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hnd, hne⟩ := hcon
  apply hnd
  refine ⟨fun c w => (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c) ∧ M.Diverges (Tree.bind c d) w ∧
    ¬ ∃ B₁ x w', M.Exits c w B₁ x w' ∧ Disjoint B₁ D ∧ M.Diverges (d x) w', ⟨⟨s, hs⟩, h, hne⟩, ?_⟩
  rintro c w ⟨⟨s, hs⟩, hdiv, hne⟩
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact Or.inl rfl
  · rw [Tree.ret_bind] at hdiv
    exact (hne ⟨∅, x, w, Exits.ret x w, Finset.disjoint_empty_left _, hdiv⟩).elim
  · rcases hdiv.proof_unfold with h0 | ⟨B, e₁, w₁, hstep, hdiv₁⟩
    · rw [Tree.bind_node] at h0
      exact (Tree.bot_ne_node a _ h0.symm).elim
    · obtain ⟨ρ, hstep', hρ⟩ := hstep.proof_rename hE (D ∪ s)
      obtain ⟨b, hb, hstep''⟩ := hstep'.of_bind_node hs (hρ.mono_right Finset.subset_union_right)
      obtain ⟨_, hsup⟩ := hstep''.fs hs
      refine Or.inr ⟨_, κ b, ρ • w₁, hstep'', ⟨_, hsup⟩, ?_, ?_⟩
      · rw [← hb]
        exact hdiv₁.smul hE ρ
      · rintro ⟨B₁, x, w', h1, hd1, h2⟩
        exact hne ⟨_, x, w', Exits.step hstep'' h1,
          Finset.disjoint_union_left.2 ⟨hρ.mono_right Finset.subset_union_left, hd1⟩, h2⟩

end Machine

end SSA
