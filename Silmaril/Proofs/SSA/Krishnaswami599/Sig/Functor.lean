module

public import Silmaril.SSA.Krishnaswami9BA.Sig.Functor.Thms
public import Silmaril.SSA.Krishnaswami599.Sig.LTmMap.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/Functor.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

public section

namespace SSA

variable {S S' S'' : Sig}

namespace LTm

variable {Γ Γ' : Ctx S} {L L' : S.LTy} {P P' : S.CTy} {A A' : S.Ty}

@[local simp]
theorem proof_castHead_heq_left (e : A = A') (t : LTm S (A :: Γ) L P) (u : LTm S Γ' L' P') :
    HEq (castHead e t) u ↔ HEq t u := by
  subst e
  rfl

@[local simp]
theorem proof_castHead_heq_right (e : A = A') (t : LTm S (A :: Γ) L P) (u : LTm S Γ' L' P') :
    HEq u (castHead e t) ↔ HEq u t := by
  subst e
  rfl

theorem proof_map_castHead (g : Sig.Hom S S') (e : A = A') (t : LTm S (A :: Γ) L P) :
    (castHead e t).map g = castHead (congrArg g.ty e) (t.map g) := by
  subst e
  rfl

end LTm

/-- The step of each case below: unfold the renaming, take the casts away, compare the two
formers, and close what is left by the hypotheses of induction and the laws of the types. -/
local macro "hmap" : tactic =>
  `(tactic| (
    simp only [LTm.map, Tm.map, Var.map, Tm.map_castTy,
      LTm.proof_map_castHead, Tm.castTy_heq_left, Tm.castTy_heq_right,
      LTm.proof_castHead_heq_left, LTm.proof_castHead_heq_right]
    congr! 1 <;>
      first
        | assumption
        | (simp only [Tm.castTy_heq_left, Tm.castTy_heq_right,
            LTm.proof_castHead_heq_left, LTm.proof_castHead_heq_right]; assumption)
        | simp [Sig.Hom.ctx, Sig.Hom.ty, Sig.Hom.lty, Sig.Hom.cty, Ty.map_comp', Ty.map_map,
            LTy.map_map, CTy.map_map]))

theorem LTm.proof_map_id {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (t : LTm S Γ L P) :
    HEq (t.map (Sig.Hom.id S)) t := by
  induction t with
  | app t v ih => have := Tm.map_id v; hmap
  | let_ v r ih => have := Tm.map_id v; hmap
  | op f v r ih => have := Tm.map_id v; hmap
  | letpair v r ih => have := Tm.map_id v; hmap
  | case v r₁ r₂ ih₁ ih₂ => have := Tm.map_id v; hmap
  | abort v => have := Tm.map_id v; hmap
  | _ => hmap

theorem LTm.proof_map_comp (h : Sig.Hom S S') (g : Sig.Hom S' S'') {Γ : Ctx S} {L : S.LTy}
    {P : S.CTy} (t : LTm S Γ L P) : HEq ((t.map h).map g) (t.map (h.comp g)) := by
  induction t with
  | app t v ih => have := Tm.map_comp h g v; hmap
  | let_ v r ih => have := Tm.map_comp h g v; hmap
  | op f v r ih => have := Tm.map_comp h g v; hmap
  | letpair v r ih => have := Tm.map_comp h g v; hmap
  | case v r₁ r₂ ih₁ ih₂ => have := Tm.map_comp h g v; hmap
  | abort v => have := Tm.map_comp h g v; hmap
  | _ => hmap

end SSA
