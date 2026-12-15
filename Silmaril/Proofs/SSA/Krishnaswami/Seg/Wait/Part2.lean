module

public import Silmaril.SSA.Krishnaswami.Seg.Wait.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Wait.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe a s l u

namespace SSA.Seg

open Nom

variable {S : Type s} {L : Type l}

variable {mv : S → Bool → S → Prop}

variable {U : Type u}

theorem proof_segPlain_ret_run (𝔸 : Type a) [DecidableEq 𝔸] [Nominal 𝔸 U] (st : S → L)
    (mv : S → Bool → S → Prop) (u : U) {X : Type u} [Nominal 𝔸 X] (x : X) (p : S) :
    ((segPlain 𝔸 st mv u).ret x).1.run p =
      { ex := {e | Moves mv e.1 p e.2.2 ∧ e.2.1 = x}
        dead := {d | ∃ m p', Moves mv m p p' ∧ d = Dead.covers (st p')}
        inf := MInf mv p } := by
  refine Obs.ext' (fun m xp => ?_) (fun d => ?_) ?_
  · constructor
    · rintro ⟨m₁, ⟨x', p₁⟩, m₂, ⟨h1, -⟩, h2, rfl⟩
      obtain ⟨rfl, h3⟩ := Obs.mem_ret_ex.1 h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      exact ⟨by simpa using h1, rfl⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨x', p'⟩ := xp
      obtain rfl : x' = x := h2
      exact ⟨m, (u, p'), 1, ⟨h1, rfl⟩, Obs.mem_ret_ex.2 ⟨rfl, rfl⟩, (mul_one m).symm⟩
  · constructor
    · rintro (h | ⟨_, _, -, h⟩)
      · exact h
      · exact h.elim
    · exact fun h => Or.inl h
  · constructor
    · rintro (h | ⟨_, _, -, h⟩)
      · exact h
      · exact h.elim
    · exact fun h => Or.inl h

end SSA.Seg
