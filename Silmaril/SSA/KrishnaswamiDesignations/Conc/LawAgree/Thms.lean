module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LawAgree.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.LawAgree

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/LawAgree.lean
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

/-! ## `observe` -/

/-- `observe`.  The precondition of the rule has `P[e/y]`, which is what the law along frames
asks. -/
theorem agreeAt_observe (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I.toInterpretation (A :: Γ)} {R : CAssn T Γ}
    (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) ξ.g l .reg)
    (hf : ∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional)
    (hR : R.Entails ((liftA T (P.subst e)).star .top)) :
    AgreeAt (.observe A P r) (r.gsubst₁ e) R :=
  proof_agreeAt_observe hW1 e r hf hR

/-! ## What the safety of a first step gives -/

/-- A safe thread tree that starts with an `observe` of a functional family: the state has a part
in the family. -/
theorem safeRet_observe_inv {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} (hf : 𝓟.Functional) {X : Type}
    [Nominal 𝔸 X] {κ : I.ty A → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRetRev I.Mt T.sem D (Tree.thrF (Tree.bind (I.observe A 𝓟) κ)) p) :
    ∃ e : I.ty A, p.1 ∈ SepAlg.star (𝓟.sat e) Set.univ :=
  proof_safeRet_observe_inv hf hs

/-- A safe thread tree that starts with an action: the action does not fault from the state of
the part alone. -/
theorem safeRet_act_inv {f : S.EOp} {a : I.ty (S.esrc f)} {X : Type} [Nominal 𝔸 X]
    {κ : I.ty (S.etrg f) → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRetRev I.Mt T.sem D (Tree.thrF (Tree.bind (I.act f a) κ)) p) :
    I.mach.step ⟨f, a⟩ p.1 ≠ none :=
  proof_safeRet_act_inv hs

/-! ## Two steps and one continuation -/

theorem bind_two {X₁ X₂ Y : Type} (t₁ : I.T X₁) (t₂ : I.T X₂) (K : X₁ × X₂ → T.Tr Y) :
    Tree.bind (Tree.thrF t₁) (fun x => Tree.bind (Tree.thrF t₂) fun y => K (x, y)) =
      Tree.bind (Tree.thrF (Tree.bind t₁ fun x => Tree.bind t₂ fun y => Tree.ret (x, y))) K :=
  proof_bind_two t₁ t₂ K

theorem bind_two' {X₁ X₂ Y : Type} (t₁ : I.T X₁) (t₂ : I.T X₂) (K : X₁ × X₂ → T.Tr Y) :
    Tree.bind (Tree.thrF t₂) (fun y => Tree.bind (Tree.thrF t₁) fun x => K (x, y)) =
      Tree.bind (Tree.thrF (Tree.bind t₂ fun y => Tree.bind t₁ fun x => Tree.ret (x, y))) K :=
  proof_bind_two' t₁ t₂ K

theorem supports_two {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂] {t₁ : I.T X₁} {t₂ : I.T X₂}
    {D : Finset 𝔸} (h₁ : Supports (↑D : Set 𝔸) t₁) (h₂ : Supports (↑D : Set 𝔸) t₂) :
    Supports (↑D : Set 𝔸)
      (Tree.bind t₁ fun x => Tree.bind t₂ fun y => (Tree.ret (x, y) : I.T (X₁ × X₂))) :=
  proof_supports_two h₁ h₂

theorem supports_two' {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂] {t₁ : I.T X₁} {t₂ : I.T X₂}
    {D : Finset 𝔸} (h₁ : Supports (↑D : Set 𝔸) t₁) (h₂ : Supports (↑D : Set 𝔸) t₂) :
    Supports (↑D : Set 𝔸)
      (Tree.bind t₂ fun y => Tree.bind t₁ fun x => (Tree.ret (x, y) : I.T (X₁ × X₂))) :=
  proof_supports_two' h₁ h₂

/-- The continuation after two steps is supported by the names known. -/
theorem funSupports_ccont₂ {A B : S.Ty} {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂]
    (r : CTm T (B :: A :: Γ) ξ.c.c l .reg) (γ : I.env Γ) (j₁ : X₁ → I.ty A) (j₂ : X₂ → I.ty B)
    (hj₁ : ∀ (π : FinPerm 𝔸) x, j₁ (π • x) = π • j₁ x)
    (hj₂ : ∀ (π : FinPerm 𝔸) x, j₂ (π • x) = π • j₂ x) {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    FunSupports (↑D : Set 𝔸)
      fun p : X₁ × X₂ => r.den (((γ, j₁ p.1), j₂ p.2) : I.env (B :: A :: Γ)) :=
  proof_funSupports_ccont₂ r γ j₁ j₂ hj₁ hj₂ hD

theorem den_lam_apply {A : S.Ty} (r : CTm T (A :: Γ) ξ.c l .reg) (γ : I.env Γ) (a : I.ty A) :
    (CTm.lam r).den γ a = r.den (γ, a) := by
  simp only [CTm.den]

/-- The tree of a region with its two newest variables in the other order. -/
theorem den_swap {A B : S.Ty} (r : CTm T (B :: A :: Γ) ξ.c.c l .reg) (γ : I.env Γ) (a : I.ty A)
    (b : I.ty B) : (r.ren MRen.swap9BA).den (((γ, b), a) : I.env (A :: B :: Γ)) = r.den ((γ, a), b) :=
    by
  rw [CTm.den_ren, Interpretation.renEnv_swap]

/-! ## `observe-discard` -/

/-- A safe thread tree that starts with an `observe`: the family is functional.  An `observe` of a
family that is not functional faults in the machine of threads. -/
theorem safeRet_observe_fun {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} {X : Type} [Nominal 𝔸 X]
    {κ : I.ty A → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRetRev I.Mt T.sem D (Tree.thrF (Tree.bind (I.observe A 𝓟) κ)) p) :
    𝓟.Functional :=
  proof_safeRet_observe_fun hs

/-- `observe-discard`: an `observe` whose witness is not used.  Nothing is asked: the safety of
the left tree gives that the family is functional and that the part has a member of it. -/
theorem agreeAt_observeDiscard (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty}
    (P : Assn I.toInterpretation (A :: Γ))
    {R : CAssn T Γ} (r : CTm T Γ ξ l .reg) : AgreeAt (.observe A P r.wkG) r R :=
  proof_agreeAt_observeDiscard hW1 P r

end Ref

end SSA.Designated
