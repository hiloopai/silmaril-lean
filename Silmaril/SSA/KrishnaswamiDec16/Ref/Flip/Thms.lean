module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Flip.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Ref.Flip

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Flip.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

variable {S : Sig}

namespace Sig.Flip

variable (F : S.Flip)

theorem scrut_subst {Γ Δ : Ctx S} (σ : Subst Γ Δ) :
    (F.scrut (Γ := Γ)).subst σ.lift = F.scrut :=
  proof_scrut_subst F σ

end Sig.Flip

namespace Ref.ModelD16

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type} [NomSepAlg 𝔸 W]
  (I : ModelD16 𝔸 S W)

theorem val_castTy {Γ : Ctx S} {A B : S.Ty} (h : A = B) (v : Tm S .pure Γ A) (γ : I.env Γ) :
    I.val (Tm.castTy h v) γ = cast (congrArg I.ty h) (I.val v γ) := by
  subst h
  rfl

/-- The value of the argument of `flip` is the argument of the choice of the scheduler. -/
theorem val_flip_unit {Γ : Ctx S} (γ : I.env Γ) : I.val I.flip.unit γ = I.sched.ch.arg :=
  I.flip_arg _

/-- A result of `flip`, as a value of `1 + 1`. -/
theorem val_flip_scrut {Γ : Ctx S} (γ : I.env Γ) (b : I.ty (S.etrg I.flip.op)) :
    I.val I.flip.scrut ((γ, b) : I.env (S.etrg I.flip.op :: Γ)) =
      cast (congrArg I.ty I.flip.trg) b := by
  rw [Sig.Flip.scrut, val_castTy]
  simp only [val]
  rfl

/-- The first result of `flip` is `ιl ()`. -/
theorem val_flip_scrut_l {Γ : Ctx S} (γ : I.env Γ) :
    I.val I.flip.scrut ((γ, I.sched.l) : I.env (S.etrg I.flip.op :: Γ)) = Sum.inl PUnit.unit := by
  refine (I.val_flip_scrut γ _).trans ?_
  show cast _ (cast _ _) = _
  rw [cast_cast, cast_eq]

/-- The second result of `flip` is `ιr ()`. -/
theorem val_flip_scrut_r {Γ : Ctx S} (γ : I.env Γ) :
    I.val I.flip.scrut ((γ, I.sched.r) : I.env (S.etrg I.flip.op :: Γ)) = Sum.inr PUnit.unit := by
  refine (I.val_flip_scrut γ _).trans ?_
  show cast _ (cast _ _) = _
  rw [cast_cast, cast_eq]

end Ref.ModelD16

end SSA
