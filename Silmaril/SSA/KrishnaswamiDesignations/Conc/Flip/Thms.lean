module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Flip.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.Flip

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Flip.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- The tree of `r ⊕ r'`: `flip`, and then the tree of the branch. -/
theorem CTm.den_choice (r r' : CTm T Γ ξ l .reg) (γ : I.env Γ) :
    (CTm.choice r r').den γ =
      Tree.bind (Tree.thrF (Tree.op I.flipS.ch)) (I.flipS.pick (r.den γ) (r'.den γ)) :=
  CTm.proof_den_choice r r' γ

/-! ## `flip-discard` -/

/-- **`flip-discard`**: `let b = flip(); r = r`, for `r` without `b`, at any precondition. -/
theorem agreeAt_flipDiscard (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    AgreeAt (.op I.flip.op I.flip.unit r.wk) r P :=
  proof_agreeAt_flipDiscard r P

/-- A choice of two trees of the model before a continuation: `flip`, and then the branch before
the continuation. -/
theorem thrF_oplus_bind {X Y : Type} (c c' : I.T X) (K : X → T.Tr Y) :
    Tree.bind (Tree.thrF (Tree.bind (Tree.op I.flipS.ch) (I.flipS.pick c c'))) K =
      Tree.bind (Tree.thrF (Tree.op I.flipS.ch))
        (I.flipS.pick (Tree.bind (Tree.thrF c) K) (Tree.bind (Tree.thrF c') K)) :=
  proof_thrF_oplus_bind c c' K

/-- **`r ⊕ r = r`**, at any precondition: the instance of `flip-discard` for the choice. -/
theorem agreeAt_choice_self (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    AgreeAt (CTm.choice r r) r P :=
  proof_agreeAt_choice_self r P

/-! ## `flip-swap` -/

/-- **`flip-swap`**: `r ⊕ r' = r' ⊕ r`, at any precondition. -/
theorem agreeAt_flipSwap (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    AgreeAt (CTm.choice r r') (CTm.choice r' r) P :=
  proof_agreeAt_flipSwap r r' P

/-- **`flip-assoc`**: `(r₁ ⊕ r₂) ⊕ r₃ = r₁ ⊕ (r₂ ⊕ r₃)`, at any precondition. -/
theorem agreeAt_flipAssoc (r₁ r₂ r₃ : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    AgreeAt (CTm.choice (CTm.choice r₁ r₂) r₃) (CTm.choice r₁ (CTm.choice r₂ r₃)) P :=
  proof_agreeAt_flipAssoc r₁ r₂ r₃ P

/-! ## `flip` commutes with any action -/

/-- **`flip-commute`**: `flip` commutes with any action,
`let b = flip(); let y = g(u); r = let y = g(u); let b = flip(); r`, at any precondition.  The
action `g` may fault from the part, and it may be blocked. -/
theorem agreeAt_flipCommute (g : S.EOp) (u : Tm S .pure ξ.ctx (S.esrc g))
    (r : CTm T (S.etrg g :: S.etrg I.flip.op :: Γ) ξ.c.c l .reg) (P : CAssn T Γ) :
    AgreeAt (.op I.flip.op I.flip.unit (.op g u.wk r))
      (.op g u (.op I.flip.op I.flip.unit (r.ren MRen.swap9BA))) P :=
  proof_agreeAt_flipCommute g u r P

end Ref

end SSA.Designated
