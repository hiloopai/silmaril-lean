module

public import Silmaril.SSA.Krishnaswami599.Sig.Functor.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.LTmMap.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.Transport.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/Functor.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

set_option linter.unusedSimpArgs false

namespace SSA.Designated

open _root_.SSA.Ref

variable {S S' S'' : Sig}

namespace ETm

variable {𝒩 : S.ThrDes} {Γ Γ' : Ctx S} {L L' : S.LTy} {P P' : S.CTy} {A A' : S.Ty}

@[local simp]
theorem proof_castHead_heq_left {𝒩' : S.ThrDes} (e : A = A') (t : ETm 𝒩 (A :: Γ) L P)
    (u : ETm 𝒩' Γ' L' P') : HEq (castHead e t) u ↔ HEq t u := by
  subst e
  rfl

@[local simp]
theorem proof_castHead_heq_right {𝒩' : S.ThrDes} (e : A = A') (t : ETm 𝒩 (A :: Γ) L P)
    (u : ETm 𝒩' Γ' L' P') : HEq u (castHead e t) ↔ HEq u t := by
  subst e
  rfl

theorem proof_map_castHead (g : Sig.Hom S S') (e : A = A') (t : ETm 𝒩 (A :: Γ) L P) :
    (castHead e t).map g = castHead (congrArg g.ty e) (t.map g) := by
  subst e
  rfl

end ETm

/-- The step of each case below: unfold the renaming, take the casts away, compare the two
formers, and close what is left by the hypotheses of induction and the laws of the types. -/
local macro "hmap" : tactic =>
  `(tactic| (
    simp only [ETm.map, LTm.map, Tm.map, Var.map, Tm.map_castTy, ETm.proof_map_castHead,
      LTm.map_castHead, Tm.castTy_heq_left, Tm.castTy_heq_right, ETm.proof_castHead_heq_left,
      ETm.proof_castHead_heq_right, LTm.castHead_heq_left, LTm.castHead_heq_right]
    congr! 1 <;>
      first
        | assumption
        | (simp only [Tm.castTy_heq_left, Tm.castTy_heq_right, ETm.proof_castHead_heq_left,
            ETm.proof_castHead_heq_right, LTm.castHead_heq_left, LTm.castHead_heq_right]; assumption)
        | simp [Sig.Hom.ctx, Sig.Hom.ty, Sig.Hom.lty, Sig.Hom.cty, Ty.map_comp', Ty.map_map,
            LTy.map_map, CTy.map_map]))

theorem ETm.proof_map_id {𝒩 : S.ThrDes} {Γ : Ctx S} {L : S.LTy} {P : S.CTy}
    (t : ETm 𝒩 Γ L P) : HEq (t.map (Sig.Hom.id S)) t := by
  induction t with
  | app t v ih => have := Tm.map_id v; hmap
  | let_ v r ih => have := Tm.map_id v; hmap
  | op f v r ih => have := Tm.map_id v; hmap
  | letpair v r ih => have := Tm.map_id v; hmap
  | case v r₁ r₂ ih₁ ih₂ => have := Tm.map_id v; hmap
  | abort v => have := Tm.map_id v; hmap
  | join v r ih => have := Tm.map_id v; hmap
  | detach v r ih => have := Tm.map_id v; hmap
  | acquire v r ih => have := Tm.map_id v; hmap
  | release v r ih => have := Tm.map_id v; hmap
  | destroy v r ih => have := Tm.map_id v; hmap
  | _ => hmap

theorem ETm.proof_map_comp (h : Sig.Hom S S') (g : Sig.Hom S' S'') {𝒩 : S.ThrDes} {Γ : Ctx S}
    {L : S.LTy} {P : S.CTy} (t : ETm 𝒩 Γ L P) :
    HEq ((t.map h).map g) (t.map (h.comp g)) := by
  induction t with
  | app t v ih => have := Tm.map_comp h g v; hmap
  | let_ v r ih => have := Tm.map_comp h g v; hmap
  | op f v r ih => have := Tm.map_comp h g v; hmap
  | letpair v r ih => have := Tm.map_comp h g v; hmap
  | case v r₁ r₂ ih₁ ih₂ => have := Tm.map_comp h g v; hmap
  | abort v => have := Tm.map_comp h g v; hmap
  | join v r ih => have := Tm.map_comp h g v; hmap
  | detach v r ih => have := Tm.map_comp h g v; hmap
  | acquire v r ih => have := Tm.map_comp h g v; hmap
  | release v r ih => have := Tm.map_comp h g v; hmap
  | destroy v r ih => have := Tm.map_comp h g v; hmap
  | _ => hmap

namespace ESig

variable {E E' E'' : ESig}

theorem proof_EAx_of_heq (E : ESig) {Γ Γ' : Ctx E.sig} {L L' : E.sig.LTy} {a b : E.Tm Γ L .reg}
    {a' b' : E.Tm Γ' L' .reg} (eΓ : Γ' = Γ) (eL : L' = L) (ha : HEq a' a) (hb : HEq b' b)
    (H : E.EAx a b) : E.EAx a' b' := by
  subst eΓ eL
  cases ha
  cases hb
  exact H

end ESig

end SSA.Designated
