module

public import Silmaril.SSA.Krishnaswami.Seg.Wait.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Wait.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe a s l u

namespace SSA.Seg

open Nom

variable {S : Type s} {L : Type l}

variable {mv : S → Bool → S → Prop}

theorem Moves.proof_trans {m m' : Mark} {p p₁ p₂ : S} (h : Moves mv m p p₁) (h' : Moves mv m' p₁ p₂) :
    Moves mv (m * m') p p₂ := by
  induction h with
  | refl => rwa [one_mul]
  | head hm _ ih =>
    rw [mul_assoc]
    exact Moves.head hm (ih h')

theorem MInf.proof_unfold {p : S} (h : MInf mv p) :
    ∃ m p', Moves mv m p p' ∧ m.marked = true ∧ MInf mv p' := by
  obtain ⟨I, hI, hstep⟩ := h
  obtain ⟨m, p', hr, hm, hI'⟩ := hstep p hI
  exact ⟨m, p', hr, hm, I, hI', hstep⟩

theorem MInf.proof_of_moves {m : Mark} {p p₁ : S} (hr : Moves mv m p p₁) (h : MInf mv p₁) :
    MInf mv p := by
  refine ⟨fun v => (∃ m, Moves mv m v p₁) ∨ MInf mv v, Or.inl ⟨m, hr⟩, ?_⟩
  rintro v (⟨m', hv⟩ | hv)
  · obtain ⟨m₂, p₂, h1, h2, h3⟩ := h.proof_unfold
    exact ⟨m' * m₂, p₂, hv.proof_trans h1, by simp [h2], Or.inr h3⟩
  · obtain ⟨m₂, p₂, h1, h2, h3⟩ := hv.proof_unfold
    exact ⟨m₂, p₂, h1, h2, Or.inr h3⟩

variable {U : Type u}

theorem proof_wait_wait (st : S → L) (mv : S → Bool → S → Prop) (u : U) :
    StObs.bind (wait st mv u) (fun _ => wait st mv u) = wait st mv u := by
  refine StObs.ext_run fun p => Obs.ext' (fun m xp => ?_) (fun d => ?_) ?_
  · constructor
    · rintro ⟨m₁, ⟨x, p₁⟩, m₂, ⟨h1, -⟩, ⟨h2, h3⟩, rfl⟩
      exact ⟨h1.proof_trans h2, h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨m, (u, xp.2), 1, ⟨h1, rfl⟩, ⟨Moves.refl _, h2⟩, (mul_one m).symm⟩
  · constructor
    · rintro (h | ⟨m₁, ⟨x, p₁⟩, ⟨h1, -⟩, m₂, p', h2, rfl⟩)
      · exact h
      · exact ⟨_, p', h1.proof_trans h2, rfl⟩
    · exact fun h => Or.inl h
  · constructor
    · rintro (h | ⟨m₁, ⟨x, p₁⟩, ⟨h1, -⟩, h2⟩)
      · exact h
      · exact MInf.proof_of_moves h1 h2
    · exact fun h => Or.inl h

end SSA.Seg
