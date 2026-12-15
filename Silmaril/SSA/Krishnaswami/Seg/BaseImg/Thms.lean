module

public import Silmaril.SSA.Krishnaswami.Seg.BaseImg.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.BaseImg

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/BaseImg.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe e e' u v w

namespace SSA.Seg

namespace Obs

variable {E : Type e} {E' : Type e'} {X : Type*} {Y : Type*} {Y' : Type*} {Z : Type*} {Z' : Type*}

variable {lab : E → Z → Prop} {lab' : E' → Z' → Prop} {F : Z → Obs E (Y ⊕ Z)}
  {G : Z' → Obs E' (Y' ⊕ Z')} {t : Z → Z'} {v : Y → Y'} {u : E → E'}

theorem img_round (hG : ∀ z, G (t z) = img (Sum.map v t) u (F z)) {m : Mark} {z : Z} {w : Z'} :
    (m, Sum.inr w) ∈ (G (t z)).ex ↔ ∃ z', w = t z' ∧ (m, Sum.inr z') ∈ (F z).ex :=
  proof_img_round hG

theorem img_exit (hG : ∀ z, G (t z) = img (Sum.map v t) u (F z)) {m : Mark} {z : Z} {y' : Y'} :
    (m, Sum.inl y') ∈ (G (t z)).ex ↔ ∃ y, v y = y' ∧ (m, Sum.inl y) ∈ (F z).ex :=
  proof_img_exit hG

theorem img_reach_map (hG : ∀ z, G (t z) = img (Sum.map v t) u (F z)) {m : Mark} {z z' : Z}
    (hr : Reach F m z z') : Reach G m (t z) (t z') :=
  proof_img_reach_map hG hr

theorem img_reach_comap (hG : ∀ z, G (t z) = img (Sum.map v t) u (F z)) {m : Mark} {z : Z}
    {w : Z'} (hr : Reach G m (t z) w) : ∃ z', w = t z' ∧ Reach F m z z' :=
  proof_img_reach_comap hG hr

theorem img_silAt_map (hG : ∀ z, G (t z) = img (Sum.map v t) u (F z))
    (hl : ∀ d z, lab d z → lab' (u d) (t z)) {d : E} {z : Z} (hs : SilAt lab F d z) :
    SilAt lab' G (u d) (t z) :=
  proof_img_silAt_map hG hl hs

theorem img_silAt_comap (hG : ∀ z, G (t z) = img (Sum.map v t) u (F z))
    (hkept : ∀ z m z', (m, Sum.inr z') ∈ (F z).ex → m.moved = false → ∀ d, lab d z → lab d z')
    {d : E} {d' : E'} {z : Z} (hd : lab d z) (hs : SilAt lab' G d' (t z)) : SilAt lab F d z :=
  proof_img_silAt_comap hG hkept hd hs

theorem img_infM_map (hG : ∀ z, G (t z) = img (Sum.map v t) u (F z)) {z : Z} (hs : InfM F z) :
    InfM G (t z) :=
  proof_img_infM_map hG hs

theorem img_infM_comap (hG : ∀ z, G (t z) = img (Sum.map v t) u (F z)) {z : Z}
    (hs : InfM G (t z)) : InfM F z :=
  proof_img_infM_comap hG hs

/-- The loop of the image of a body is the image of the loop. -/
theorem dagger_img (hG : ∀ z, G (t z) = img (Sum.map v t) u (F z))
    (hl : ∀ d z, lab d z → lab' (u d) (t z))
    (hl' : ∀ d' z, lab' d' (t z) → ∃ d, u d = d' ∧ lab d z)
    (hkept : ∀ z m z', (m, Sum.inr z') ∈ (F z).ex → m.moved = false → ∀ d, lab d z → lab d z')
    (z : Z) : dagger lab' G (t z) = img v u (dagger lab F z) :=
  proof_dagger_img hG hl hl' hkept z

end Obs

end SSA.Seg
