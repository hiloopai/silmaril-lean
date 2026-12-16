module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Flip.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.Flip

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Flip.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

/-- The tree of `r ⊕ r'`: `flip`, and then the tree of the branch. -/
theorem CTmD16.den_choice (r r' : CTmD16 T Γ l .reg) (γ : I.env Γ) :
    (CTmD16.choice r r').den γ =
      Tree.bind (Tree.thrF (Tree.op I.flipS.ch)) (I.flipS.pick (r.den γ) (r'.den γ)) :=
  CTmD16.proof_den_choice r r' γ

/-! ## `flip-discard` -/

/-- **`flip-discard`**: `let b = flip(); r = r`, for `r` without `b`, at any precondition. -/
theorem agreeAt_flipDiscard (r : CTmD16 T Γ l .reg) (P : CAssnD16 T Γ) :
    AgreeAtD16 (.op I.flip.op I.flip.unit r.wk) r P :=
  proof_agreeAt_flipDiscard r P

/-- A choice of two trees of the model before a continuation: `flip`, and then the branch before
the continuation. -/
theorem thrF_oplus_bind {X Y : Type} (c c' : I.T X) (K : X → T.Tr Y) :
    Tree.bind (Tree.thrF (Tree.bind (Tree.op I.flipS.ch) (I.flipS.pick c c'))) K =
      Tree.bind (Tree.thrF (Tree.op I.flipS.ch))
        (I.flipS.pick (Tree.bind (Tree.thrF c) K) (Tree.bind (Tree.thrF c') K)) :=
  proof_thrF_oplus_bind c c' K

/-- **`r ⊕ r = r`**, at any precondition: the instance of `flip-discard` for the choice. -/
theorem agreeAt_choice_selfD16 (r : CTmD16 T Γ l .reg) (P : CAssnD16 T Γ) :
    AgreeAtD16 (CTmD16.choice r r) r P :=
  proof_agreeAt_choice_selfD16 r P

/-! ## `flip-swap` -/

/-- **`flip-swap`**: `r ⊕ r' = r' ⊕ r`, at any precondition. -/
theorem agreeAt_flipSwap (r r' : CTmD16 T Γ l .reg) (P : CAssnD16 T Γ) :
    AgreeAtD16 (CTmD16.choice r r') (CTmD16.choice r' r) P :=
  proof_agreeAt_flipSwap r r' P

/-- **`flip-assoc`**: `(r₁ ⊕ r₂) ⊕ r₃ = r₁ ⊕ (r₂ ⊕ r₃)`, at any precondition. -/
theorem agreeAt_flipAssoc (r₁ r₂ r₃ : CTmD16 T Γ l .reg) (P : CAssnD16 T Γ) :
    AgreeAtD16 (CTmD16.choice (CTmD16.choice r₁ r₂) r₃) (CTmD16.choice r₁ (CTmD16.choice r₂ r₃)) P :=
  proof_agreeAt_flipAssoc r₁ r₂ r₃ P

/-! ## `flip` commutes with any action -/

/-- **`flip-commute`**: `flip` commutes with any action,
`let b = flip(); let y = g(u); r = let y = g(u); let b = flip(); r`, at any precondition.  The
action `g` may fault from the part, and it may be blocked. -/
theorem agreeAt_flipCommute (g : S.EOp) (u : Tm S .pure Γ (S.esrc g))
    (r : CTmD16 T (S.etrg g :: S.etrg I.flip.op :: Γ) l .reg) (P : CAssnD16 T Γ) :
    AgreeAtD16 (.op I.flip.op I.flip.unit (.op g u.wk r))
      (.op g u (.op I.flip.op I.flip.unit (r.ren Ren.swap))) P :=
  proof_agreeAt_flipCommute g u r P

end Ref

end SSA
