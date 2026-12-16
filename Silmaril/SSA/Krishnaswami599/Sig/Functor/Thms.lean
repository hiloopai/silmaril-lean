module

public import Silmaril.SSA.Krishnaswami9BA.Sig.Functor.Thms
public import Silmaril.SSA.Krishnaswami599.Sig.LTmMap.Thms
import Silmaril.Proofs.SSA.Krishnaswami599.Sig.Functor

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/Functor.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

@[expose] public section

namespace SSA

variable {S S' S'' : Sig}

namespace LTm

variable {Γ Γ' : Ctx S} {L L' : S.LTy} {P P' : S.CTy} {A A' : S.Ty}

@[simp]
theorem castHead_heq_left (e : A = A') (t : LTm S (A :: Γ) L P) (u : LTm S Γ' L' P') :
    HEq (castHead e t) u ↔ HEq t u :=
  proof_castHead_heq_left e t u

@[simp]
theorem castHead_heq_right (e : A = A') (t : LTm S (A :: Γ) L P) (u : LTm S Γ' L' P') :
    HEq u (castHead e t) ↔ HEq u t :=
  proof_castHead_heq_right e t u

theorem map_castHead (g : Sig.Hom S S') (e : A = A') (t : LTm S (A :: Γ) L P) :
    (castHead e t).map g = castHead (congrArg g.ty e) (t.map g) :=
  proof_map_castHead g e t

end LTm

/-- **The renaming of a term of λ_lab along the identity is the term.** -/
theorem LTm.map_id {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (t : LTm S Γ L P) :
    HEq (t.map (Sig.Hom.id S)) t :=
  LTm.proof_map_id t

/-- **The renaming of a term of λ_lab along a composite.** -/
theorem LTm.map_comp (h : Sig.Hom S S') (g : Sig.Hom S' S'') {Γ : Ctx S} {L : S.LTy}
    {P : S.CTy} (t : LTm S Γ L P) : HEq ((t.map h).map g) (t.map (h.comp g)) :=
  LTm.proof_map_comp h g t

end SSA
