module

public import Silmaril.SSA.KrishnaswamiDec16.Par.Flip.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.LawAgree.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.TermPure.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Flip.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The equations of `flip` (notes/concurrent/ghost.md, "The operations")

The calculus is over a signature with a choice: a model designates an action `flip : 1 → 1 + 1`
(`Model.flip`), whose step returns either injection and changes nothing (`Model.flip_step`).  So
the machine of the model is a machine with a choice (`Model.sched`), and so is the machine of
threads (`Model.flipS`, by `Machine.Sched.ghostT`).  The region axioms of `flip` hold in every
model, at the level of the heap equations (`Ref.AgreeAt`), for any precondition, by the laws of a
machine with a choice (`Par/Flip.lean`):

* `CTm.den_choice`: the tree of `r ⊕ r'` (`CTm.choice`, `Conc/TermPure.lean`): `flip`, and then
  the tree of the branch.
* `agreeAt_flipDiscard`: `flip-discard`, `let b = flip(); r = r`, `b` not in `r`.
* `agreeAt_flipSwap`: `flip-swap`, `r ⊕ r' = r' ⊕ r`.
* `agreeAt_flipAssoc`: `flip-assoc`, `(r₁ ⊕ r₂) ⊕ r₃ = r₁ ⊕ (r₂ ⊕ r₃)`.
* `agreeAt_flipCommute`: `flip-commute`, `flip` commutes with any action `g`,
  `let b = flip(); let y = g(u); r = let y = g(u); let b = flip(); r`.  Nothing is asked of `g`:
  it may fault from the part, and it may be blocked.
* `agreeAt_choice_self`: `r ⊕ r = r`, the instance of `flip-discard` that `≲` is reflexive by.

From `AgreeAt`, `Ref.AgreeAt.poolEqAt` gives pools that show the same and `Ref.AgreeAt.teqAt`
equality at a type, for two sides that are valid.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

/-- `flip` in the machine of threads of the model. -/
noncomputable abbrev ModelD16.flipS (I : ModelD16 𝔸 S W) : I.Mt.Sched :=
  I.sched.ghostT (TyDen I.base)

/-- A result of `flip` is one of the two. -/
theorem ModelD16.flipS_cases (b : I.sig.R I.flipS.ch) : b = I.flipS.l ∨ b = I.flipS.r :=
  I.flip_cases b

/-- The tree of the action `flip()`. -/
theorem act_flip (γ : I.env Γ) :
    I.act I.flip.op (I.val I.flip.unit γ) = Tree.op I.flipS.ch :=
  congrArg (fun a => I.act I.flip.op a) (I.val_flip_unit γ)

/-- The tree of `let b = flip(); r`. -/
theorem den_flip (r : CTmD16 T (S.etrg I.flip.op :: Γ) l .reg) (γ : I.env Γ) :
    (CTmD16.op I.flip.op I.flip.unit r).den γ =
      Tree.bind (Tree.thrF (Tree.op I.flipS.ch)) ((CTmD16.lam r).den γ) :=
  (den_opD16 _ r γ).trans
    (congrArg (fun t => Tree.bind (Tree.thrF t) ((CTmD16.lam r).den γ)) (act_flip γ))

theorem supports_flip (D : Finset 𝔸) :
    Supports (↑D : Set 𝔸) (Tree.op I.flipS.ch : I.T _) :=
  fun π _ => I.flipS.smul_op π

theorem funSupports_const {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {D : Finset 𝔸}
    {t : T.Tr Y} (ht : Supports (↑D : Set 𝔸) t) : FunSupports (↑D : Set 𝔸) fun _ : X => t :=
  fun π hπ _ => ht π hπ

theorem supports_denD (r : CTmD16 T Γ l .reg) (γ : I.env Γ) {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    Supports (↑D : Set 𝔸) (r.den γ) :=
  (CTmD16.supports_den r γ).mono (Finset.coe_subset.2 hD)

/-- The names known support an action at a value of the environment. -/
theorem ModelD16.supports_actD (I : ModelD16 𝔸 S W) (f : S.EOp) (v : Tm S .pure Γ (S.esrc f))
    (γ : I.env Γ) {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    Supports (↑D : Set 𝔸) (I.act f (I.val v γ)) :=
  (supports_actD16 (I := I) v γ).mono (Finset.coe_subset.2 hD)

/-- A `case` on a result of `flip` that is `ιl ()`. -/
theorem den_case_flip_l (r₁ r₂ : CTmD16 T (.unit :: S.etrg I.flip.op :: Γ) l .reg) (γ : I.env Γ) :
    (CTmD16.case I.flip.scrut r₁ r₂).den ((γ, I.sched.l) : I.env (S.etrg I.flip.op :: Γ)) =
      r₁.den (((γ, I.sched.l), PUnit.unit) : I.env (.unit :: S.etrg I.flip.op :: Γ)) := by
  simp only [CTmD16.den, I.val_flip_scrut_l γ]

/-- A `case` on a result of `flip` that is `ιr ()`. -/
theorem den_case_flip_r (r₁ r₂ : CTmD16 T (.unit :: S.etrg I.flip.op :: Γ) l .reg) (γ : I.env Γ) :
    (CTmD16.case I.flip.scrut r₁ r₂).den ((γ, I.sched.r) : I.env (S.etrg I.flip.op :: Γ)) =
      r₂.den (((γ, I.sched.r), PUnit.unit) : I.env (.unit :: S.etrg I.flip.op :: Γ)) := by
  simp only [CTmD16.den, I.val_flip_scrut_r γ]

/-! ## `flip-assoc` -/

/-- The three branches of `flip-assoc`. -/
inductive Three : Type
  | one
  | two
  | three

/-- The branch of a name of the three. -/
def Three.pick {α : Type} (c₁ c₂ c₃ : α) : Three → α
  | .one => c₁
  | .two => c₂
  | .three => c₃

end Ref

end SSA
