module

public import Silmaril.SSA.Krishnaswami.Par.Defs.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Defs.lean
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

theorem ExitsD.proof_mono {D D' : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsD D c w B x w') (hD : D' ⊆ D) : M.ExitsD D' c w B x w' := by
  induction h generalizing D' with
  | ret D x w => exact ExitsD.ret D' x w
  | step hs hd _ ih =>
    exact ExitsD.step hs (hd.mono_right hD) (ih (Finset.union_subset_union_left hD))

theorem ExitsD.proof_disjoint {D : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsD D c w B x w') : Disjoint B D := by
  induction h with
  | ret D x w => exact Finset.disjoint_empty_left _
  | step hs hd _ ih =>
    rw [Finset.disjoint_union_left]
    exact ⟨hd, ih.mono_right Finset.subset_union_left⟩

theorem ExitsAv.proof_exitsD {D : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsAv D c w B x w') : M.ExitsD D c w B x w' := by
  induction h with
  | ret D x w => exact ExitsD.ret D x w
  | step hs hd _ ih =>
    refine ExitsD.step hs.step hd (ih.proof_mono ?_)
    intro a ha
    rcases Finset.mem_union.1 ha with h1 | h1
    · simp [h1]
    · simp [hs.subset h1]

theorem ReachesD.proof_disjoint {D : Finset 𝔸} {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸}
    (h : M.ReachesD D c w B c' w') : Disjoint B D := by
  induction h with
  | refl D c w => exact Finset.disjoint_empty_left _
  | step hs hd _ ih =>
    rw [Finset.disjoint_union_left]
    exact ⟨hd, ih.mono_right Finset.subset_union_left⟩

theorem ReachesD.proof_trans {D : Finset 𝔸} {c c' c'' : Tree S.R X} {w w' w'' : W} {B B' : Finset 𝔸}
    (h : M.ReachesD D c w B c' w') (h' : M.ReachesD (D ∪ B) c' w' B' c'' w'') :
    M.ReachesD D c w (B ∪ B') c'' w'' := by
  induction h with
  | refl D c w =>
    rw [Finset.union_empty] at h'
    rw [Finset.empty_union]
    exact h'
  | @step D c c₁ c₂ w w₁ w₂ B₁ B₂ hs hd _ ih =>
    rw [Finset.union_assoc]
    refine ReachesD.step hs hd (ih ?_)
    rwa [Finset.union_assoc]

theorem DivD.proof_diverges {D : Finset 𝔸} {c : Tree S.R X} {w : W} (h : M.DivD D c w) :
    M.Diverges c w := by
  obtain ⟨I, hI, hstep⟩ := h
  refine ⟨fun c w => ∃ D, I D c w, ⟨D, hI⟩, ?_⟩
  rintro c w ⟨D, hD⟩
  rcases hstep D c w hD with h0 | ⟨B, c', w', hs, -, hI'⟩
  · exact Or.inl h0
  · exact Or.inr ⟨B, c', w', hs, _, hI'⟩

theorem Diverges.proof_divD (hE : M.Equivariant) (hI : M.NoInvent) {c : Tree S.R X} {w : W}
    (h : M.Diverges c w) {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c) (D : Finset 𝔸) :
    M.DivD D c w := by
  refine ⟨fun _ c w => M.Diverges c w ∧ ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c, ⟨h, s, hs⟩, ?_⟩
  rintro D c w ⟨hd, s, hs⟩
  rcases hd.unfold with h0 | ⟨B, c', w', hst, hd'⟩
  · exact Or.inl h0
  · obtain ⟨ρ, hst', hρD⟩ := hst.rename hE D
    exact Or.inr ⟨_, _, _, hst', hρD, hd'.smul hE ρ, _, (hst'.supports hI hs).1⟩

theorem DivD.proof_step {D : Finset 𝔸} {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸}
    (hs : M.Step c w B c' w') (hd : Disjoint B D) (h : M.DivD (D ∪ B) c' w') : M.DivD D c w := by
  obtain ⟨I, hI, hstep⟩ := h
  refine ⟨fun E e v => I E e v ∨ (E = D ∧ e = c ∧ v = w), Or.inr ⟨rfl, rfl, rfl⟩, ?_⟩
  rintro E e v (hi | ⟨rfl, rfl, rfl⟩)
  · rcases hstep E e v hi with h0 | ⟨B', e', v', hs', hd', hi'⟩
    · exact Or.inl h0
    · exact Or.inr ⟨B', e', v', hs', hd', Or.inl hi'⟩
  · exact Or.inr ⟨B, c', w', hs, hd, Or.inl hI⟩

theorem DivD.proof_unfold {D : Finset 𝔸} {c : Tree S.R X} {w : W} (h : M.DivD D c w) :
    c = ⊥ ∨ ∃ B c' w', M.Step c w B c' w' ∧ Disjoint B D ∧ M.DivD (D ∪ B) c' w' := by
  obtain ⟨I, hI, hstep⟩ := h
  rcases hstep D c w hI with h0 | ⟨B, c', w', hs, hd, hI'⟩
  · exact Or.inl h0
  · exact Or.inr ⟨B, c', w', hs, hd, I, hI', hstep⟩

variable (M)

variable {M}

theorem PDiv.proof_unfold {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w : W}
    (h : M.PDiv D c₁ c₂ w) : c₁ = ⊥ ∨ c₂ = ⊥ ∨
      ∃ B c₁' c₂' w', M.PStep c₁ c₂ w B c₁' c₂' w' ∧ Disjoint B D ∧ M.PDiv (D ∪ B) c₁' c₂' w' := by
  obtain ⟨I, hI, hstep⟩ := h
  rcases hstep D c₁ c₂ w hI with h0 | h0 | ⟨B, c₁', c₂', w', hs, hd, hI'⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr ⟨B, c₁', c₂', w', hs, hd, I, hI', hstep⟩)

theorem PDiv.proof_step {D : Finset 𝔸} {c₁ c₁' : Tree S.R X} {c₂ c₂' : Tree S.R Y} {w w' : W}
    {B : Finset 𝔸} (hs : M.PStep c₁ c₂ w B c₁' c₂' w') (hd : Disjoint B D)
    (h : M.PDiv (D ∪ B) c₁' c₂' w') : M.PDiv D c₁ c₂ w := by
  obtain ⟨I, hI, hstep⟩ := h
  refine ⟨fun E e₁ e₂ v => I E e₁ e₂ v ∨ (E = D ∧ e₁ = c₁ ∧ e₂ = c₂ ∧ v = w),
    Or.inr ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro E e₁ e₂ v (hi | ⟨rfl, rfl, rfl, rfl⟩)
  · rcases hstep E e₁ e₂ v hi with h0 | h0 | ⟨B', e₁', e₂', v', hs', hd', hi'⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr ⟨B', e₁', e₂', v', hs', hd', Or.inl hi'⟩)
  · exact Or.inr (Or.inr ⟨B, c₁', c₂', w', hs, hd, Or.inl hI⟩)

theorem DivD.proof_pDiv_left {D : Finset 𝔸} {c₁ : Tree S.R X} {w : W} (h : M.DivD D c₁ w)
    (c₂ : Tree S.R Y) : M.PDiv D c₁ c₂ w := by
  refine ⟨fun D e₁ e₂ v => M.DivD D e₁ v ∧ e₂ = c₂, ⟨h, rfl⟩, ?_⟩
  rintro D e₁ e₂ v ⟨hd, rfl⟩
  rcases hd.proof_unfold with h0 | ⟨B, e₁', v', hs, hdis, hd'⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inr ⟨B, e₁', e₂, v', PStep.left hs, hdis, hd', rfl⟩)

theorem DivD.proof_pDiv_right {D : Finset 𝔸} {c₂ : Tree S.R Y} {w : W} (h : M.DivD D c₂ w)
    (c₁ : Tree S.R X) : M.PDiv D c₁ c₂ w := by
  refine ⟨fun D e₁ e₂ v => M.DivD D e₂ v ∧ e₁ = c₁, ⟨h, rfl⟩, ?_⟩
  rintro D e₁ e₂ v ⟨hd, rfl⟩
  rcases hd.proof_unfold with h0 | ⟨B, e₂', v', hs, hdis, hd'⟩
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr ⟨B, e₁, e₂', v', PStep.right hs, hdis, hd', rfl⟩)

theorem ReachesD.proof_pDiv_right {D : Finset 𝔸} {c₂ c₂' : Tree S.R Y} {w w' : W} {B : Finset 𝔸}
    (h : M.ReachesD D c₂ w B c₂' w') {c₁ : Tree S.R X} (hd : M.PDiv (D ∪ B) c₁ c₂' w') :
    M.PDiv D c₁ c₂ w := by
  induction h with
  | refl D c w => rwa [Finset.union_empty] at hd
  | step hs hdis _ ih =>
    refine PDiv.proof_step (PStep.right hs) hdis (ih ?_)
    rwa [Finset.union_assoc]

theorem ExitsD.proof_pExits_left {D : Finset 𝔸} {c₁ : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsD D c₁ w B x w') (y : Y) : M.PExits D c₁ (Tree.ret y) w B x y w' := by
  induction h with
  | ret D x w => exact PExits.ret D x y w
  | step hs hd _ ih => exact PExits.step (PStep.left hs) hd ih

theorem PExits.proof_of_seq {D : Finset 𝔸} {c₂ : Tree S.R Y} {w w₂ : W} {B₂ : Finset 𝔸} {y : Y}
    (h₂ : M.ExitsD D c₂ w B₂ y w₂) {c₁ : Tree S.R X} {w' : W} {B₁ : Finset 𝔸} {x : X}
    (h₁ : M.ExitsD (D ∪ B₂) c₁ w₂ B₁ x w') : M.PExits D c₁ c₂ w (B₂ ∪ B₁) x y w' := by
  induction h₂ with
  | ret D y w =>
    rw [Finset.union_empty] at h₁
    rw [Finset.empty_union]
    exact h₁.proof_pExits_left y
  | step hs hd _ ih =>
    rw [Finset.union_assoc]
    refine PExits.step (PStep.right hs) hd (ih ?_)
    rwa [Finset.union_assoc]

end Machine

end SSA
