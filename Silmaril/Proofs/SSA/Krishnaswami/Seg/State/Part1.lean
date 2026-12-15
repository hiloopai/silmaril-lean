module

public import Silmaril.SSA.Krishnaswami.Seg.State.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/State.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe a s e u v

namespace SSA.Seg

open Nom

variable {S : Type s} {E : Type e}

namespace StObs

variable {lab : E → S → Prop} {X Y Z : Type u}

theorem proof_body_round {f : X → StObs lab (Y ⊕ X)} {m : Mark} {x x' : X} {p p' : S} :
    (m, Sum.inr (x', p')) ∈ (body f (x, p)).ex ↔ (m, (Sum.inr x', p')) ∈ ((f x).run p).ex := by
  constructor
  · rintro ⟨⟨e, q⟩, he, h2⟩
    rcases e with y | x''
    · exact absurd h2 (by simp [distr])
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj h2)
      exact he
  · exact fun he => ⟨(Sum.inr x', p'), he, rfl⟩

theorem proof_body_exit {f : X → StObs lab (Y ⊕ X)} {m : Mark} {x : X} {y : Y} {p p' : S} :
    (m, Sum.inl (y, p')) ∈ (body f (x, p)).ex ↔ (m, (Sum.inl y, p')) ∈ ((f x).run p).ex := by
  constructor
  · rintro ⟨⟨e, q⟩, he, h2⟩
    rcases e with y' | x''
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj h2)
      exact he
    · exact absurd h2 (by simp [distr])
  · exact fun he => ⟨(Sum.inl y, p'), he, rfl⟩

theorem proof_reach_kept {f : X → StObs lab (Y ⊕ X)} {m : Mark} {z z' : X × S}
    (h : Obs.Reach (body f) m z z') (hm : m.moved = false) (d : E) (hl : lab d z.2) :
    lab d z'.2 := by
  induction h with
  | refl => exact hl
  | @head a b z z₁ z₂ hr _ ih =>
    have hm' : a.moved = false ∧ b.moved = false := by simpa using hm
    obtain ⟨x, p⟩ := z
    obtain ⟨x₁, p₁⟩ := z₁
    exact ih hm'.2 ((f x).kept p a _ p₁ (proof_body_round.1 hr) hm'.1 d hl)

end StObs

end SSA.Seg
