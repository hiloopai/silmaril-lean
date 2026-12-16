module

public import Silmaril.SSA.Refinement.Outbox.Defs

/-! New Silmaril proof for Neel Krishnaswami's *ssa-v2*, concurrent
refinement §4.11, H3. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.Outbox

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

namespace Proofs

variable {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {G : Finset A}

theorem named (h : E.Named G) : (recorder E).Named G := by
  constructor
  · intro π hπ q
    cases q with
    | inl q => exact h.part π hπ q
    | inr z => rfl
  · intro π hπ q B N l b q' hm
    cases hm with
    | follow hm => exact .follow (h.move π hπ _ _ _ _ _ _ hm)
    | collect hp hj =>
      have h₁ := NomSepAlg.join_smul π hp
      have h₂ := NomSepAlg.join_smul π hj
      rw [smul_optTok] at h₁
      rw [← h.part π hπ] at h₂
      rw [Finset.map_empty]
      exact Record.collect h₁ h₂
  · intro _ _ _ _ _ _ hm
    cases hm with
    | follow hm => exact h.known _ _ _ _ _ _ hm
    | collect => exact Finset.Subset.refl _
  · intro s _ _ _ _ _ _ hG hq hm
    cases hm with
    | follow hm =>
      obtain ⟨hq', hl⟩ := h.made _ _ _ _ _ _ _ hG (fun π hπ => Sum.inl.inj (hq π hπ)) hm
      exact ⟨fun π hπ => congrArg Sum.inl (hq' π hπ), hl⟩
    | @collect q t x p o r g hp hj =>
      let l := MvLbl.cont t x p o
      have hl : Supports (↑(s ∪ ∅ ∪ l.given) : Set A) l :=
        MvLbl.supports_iff.mpr Finset.subset_union_right
      refine ⟨?_, hl⟩
      intro π hπ
      have fix : ∀ a ∈ s, π a = a := fun a ha =>
        hπ a (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
      have eq : π • q = q := Sum.inl.inj (hq π fix)
      have el := hl π hπ
      obtain ⟨et, _, ep, eo⟩ := MvLbl.cont.inj el
      have h₁ := NomSepAlg.join_smul π hp
      rw [smul_optTok, et, ep, eo] at h₁
      have h₂ := NomSepAlg.join_smul π hj
      rw [← h.part π (fun a ha => fix a (hG ha)), eq, join_func h₁ hp] at h₂
      change Sum.inr (π • q, π • l, π • g) = Sum.inr (q, l, g)
      rw [eq, el, join_func h₂ hj]
  · intro _ _ _ _ _ _ hm
    cases hm with
    | follow hm => exact h.fresh _ _ _ _ _ _ hm
    | collect => exact Finset.Subset.refl _

end Proofs
end SSA.Refinement.Outbox
