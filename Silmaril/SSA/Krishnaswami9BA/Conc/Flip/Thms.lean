module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Flip.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.LawAgree.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.TermPure.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.Flip

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Flip.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- The tree of the action `flip()`, for its argument as a value of a term. -/
theorem act_flip_lg (γ : I.env Γ) :
    I.act I.flip.op (I.val (Tm.lg (c := ξ) I.flip.unit) γ) = Tree.op I.flipS.ch :=
  proof_act_flip_lg γ

/-- The tree of `let b = flip(); r`. -/
theorem den_flip9BA (r : CTm9BA T (S.etrg I.flip.op :: Γ) ξ.c l .reg) (γ : I.env Γ) :
    (CTm9BA.op I.flip.op I.flip.unit r).den γ =
      Tree.bind (Tree.thrF (Tree.op I.flipS.ch)) ((CTm9BA.lam r).den γ) :=
  proof_den_flip9BA r γ

theorem supports_denD9BA (r : CTm9BA T Γ ξ l .reg) (γ : I.env Γ) {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    Supports (↑D : Set 𝔸) (r.den γ) :=
  proof_supports_denD9BA r γ hD

/-- The scrutinee of a result of `flip` that is `ιl ()`, as a value of a term. -/
theorem val_flip_scrut_lg_l (γ : I.env Γ) :
    I.val (Tm.lg (c := ξ.c) I.flip.scrut) ((γ, I.sched.l) : I.env (S.etrg I.flip.op :: Γ)) =
      Sum.inl PUnit.unit :=
  proof_val_flip_scrut_lg_l γ

/-- The scrutinee of a result of `flip` that is `ιr ()`, as a value of a term. -/
theorem val_flip_scrut_lg_r (γ : I.env Γ) :
    I.val (Tm.lg (c := ξ.c) I.flip.scrut) ((γ, I.sched.r) : I.env (S.etrg I.flip.op :: Γ)) =
      Sum.inr PUnit.unit :=
  proof_val_flip_scrut_lg_r γ

/-- A `case` on a result of `flip` that is `ιl ()`. -/
theorem den_case_flip_l9BA (r₁ r₂ : CTm9BA T (.unit :: S.etrg I.flip.op :: Γ) ξ.c.c l .reg) (γ : I.env Γ)
    :
    (CTm9BA.case I.flip.scrut r₁ r₂).den ((γ, I.sched.l) : I.env (S.etrg I.flip.op :: Γ)) =
      r₁.den (((γ, I.sched.l), PUnit.unit) : I.env (.unit :: S.etrg I.flip.op :: Γ)) :=
  proof_den_case_flip_l9BA r₁ r₂ γ

/-- A `case` on a result of `flip` that is `ιr ()`. -/
theorem den_case_flip_r9BA (r₁ r₂ : CTm9BA T (.unit :: S.etrg I.flip.op :: Γ) ξ.c.c l .reg) (γ : I.env Γ)
    :
    (CTm9BA.case I.flip.scrut r₁ r₂).den ((γ, I.sched.r) : I.env (S.etrg I.flip.op :: Γ)) =
      r₂.den (((γ, I.sched.r), PUnit.unit) : I.env (.unit :: S.etrg I.flip.op :: Γ)) :=
  proof_den_case_flip_r9BA r₁ r₂ γ

/-- The tree of `r ⊕ r'`: `flip`, and then the tree of the branch. -/
theorem CTm9BA.den_choice (r r' : CTm9BA T Γ ξ l .reg) (γ : I.env Γ) :
    (CTm9BA.choice r r').den γ =
      Tree.bind (Tree.thrF (Tree.op I.flipS.ch)) (I.flipS.pick (r.den γ) (r'.den γ)) :=
  CTm9BA.proof_den_choice r r' γ

/-! ## `flip-discard` -/

/-- **`flip-discard`**: `let b = flip(); r = r`, for `r` without `b`, at any precondition. -/
theorem agreeAt_flipDiscard9BA (r : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) :
    AgreeAt9BA (.op I.flip.op I.flip.unit r.wk) r P :=
  proof_agreeAt_flipDiscard9BA r P

/-- **`r ⊕ r = r`**, at any precondition: the instance of `flip-discard` for the choice. -/
theorem agreeAt_choice_self9BA (r : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) :
    AgreeAt9BA (CTm9BA.choice r r) r P :=
  proof_agreeAt_choice_self9BA r P

/-! ## `flip-swap` -/

/-- **`flip-swap`**: `r ⊕ r' = r' ⊕ r`, at any precondition. -/
theorem agreeAt_flipSwap9BA (r r' : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) :
    AgreeAt9BA (CTm9BA.choice r r') (CTm9BA.choice r' r) P :=
  proof_agreeAt_flipSwap9BA r r' P

/-- **`flip-assoc`**: `(r₁ ⊕ r₂) ⊕ r₃ = r₁ ⊕ (r₂ ⊕ r₃)`, at any precondition. -/
theorem agreeAt_flipAssoc9BA (r₁ r₂ r₃ : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) :
    AgreeAt9BA (CTm9BA.choice (CTm9BA.choice r₁ r₂) r₃) (CTm9BA.choice r₁ (CTm9BA.choice r₂ r₃)) P :=
  proof_agreeAt_flipAssoc9BA r₁ r₂ r₃ P

/-! ## `flip` commutes with any action -/

/-- **`flip-commute`**: `flip` commutes with any action,
`let b = flip(); let y = g(u); r = let y = g(u); let b = flip(); r`, at any precondition.  The
action `g` may fault from the part, and it may be blocked. -/
theorem agreeAt_flipCommute9BA (g : S.EOp) (u : Tm S .pure ξ.ctx (S.esrc g))
    (r : CTm9BA T (S.etrg g :: S.etrg I.flip.op :: Γ) ξ.c.c l .reg) (P : CAssnD16 T Γ) :
    AgreeAt9BA (.op I.flip.op I.flip.unit (.op g u.wk r))
      (.op g u (.op I.flip.op I.flip.unit (r.ren MRen.swap9BA))) P :=
  proof_agreeAt_flipCommute9BA g u r P

end Ref

end SSA
