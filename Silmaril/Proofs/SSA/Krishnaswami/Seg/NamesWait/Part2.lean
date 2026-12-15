module

public import Silmaril.SSA.Krishnaswami.Seg.NamesWait.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/NamesWait.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe a u p l

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]
  {P : Type p} [Nominal 𝔸 P] {L : Type l} [Nominal 𝔸 L]

variable {E : NEnv 𝔸 P L}

variable (E)

variable {E}

variable (E)

theorem proof_waitS_waitS : NSeg.bind (waitS.{a, u} E) (fun _ => waitS E) = waitS E := by
  refine Subtype.ext ?_
  rw [NSeg.bind_val _ (NSeg.adm_const _)]
  funext p
  show Obs.bind (waitN E p) (ext fun (_ : Pt.{u}) p => (waitN E p : NObs 𝔸 P L Pt.{u})) =
    waitN E p
  refine Obs.ext' (fun m o => ?_) (fun d => ?_) ?_
  · constructor
    · rintro ⟨m₁, o₁, m₂, ⟨N, p₁, h1, rfl⟩, h2, rfl⟩
      rw [ext_waitN h1] at h2
      obtain ⟨o', ⟨N', p₂, h3, rfl⟩, rfl⟩ := h2
      exact ⟨N ∪ N', p₂, h1.trans h3, rfl⟩
    · rintro ⟨N, p', h, e⟩
      refine ⟨m, Res.mk N (Pt.pt, p'), 1, ⟨N, p', h, rfl⟩, ?_, (mul_one m).symm⟩
      rw [ext_waitN h]
      refine ⟨Res.mk ∅ (Pt.pt, p'), ⟨∅, p', NMoves.refl p', rfl⟩, ?_⟩
      rw [Res.nu_mk, Finset.union_empty]
      exact e.symm
  · constructor
    · rintro (h | ⟨m₁, o₁, ⟨N, p₁, h1, rfl⟩, h2⟩)
      · exact h
      · rw [ext_waitN h1] at h2
        obtain ⟨d₀, ⟨m₂, N', p₂, h3, rfl⟩, rfl⟩ := h2
        exact ⟨m₁ * m₂, N ∪ N', p₂, h1.trans h3, rfl⟩
    · exact fun h => Or.inl h
  · constructor
    · rintro (h | ⟨m₁, o₁, ⟨N, p₁, h1, rfl⟩, h2⟩)
      · exact h
      · rw [ext_waitN h1] at h2
        exact NMInf.of_moves h1 h2
    · exact fun h => Or.inl h

end SSA.Seg
