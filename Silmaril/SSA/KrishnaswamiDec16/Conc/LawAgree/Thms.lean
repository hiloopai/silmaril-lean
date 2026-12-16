module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.LawAgree.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.LawAgree

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/LawAgree.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

/-! ## `observe` -/

/-- `observe`.  The precondition of the rule has `P[e/y]`, which is what the law along frames
asks. -/
theorem agreeAt_observeD16 (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : AssnD16 I (A :: Γ)} {R : CAssnD16 T Γ}
    (e : Tm S .pure Γ A) (r : CTmD16 T (A :: Γ) l .reg)
    (hf : ∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional)
    (hR : R.Entails ((liftAD16 T (P.subst e)).star .top)) :
    AgreeAtD16 (.observe A P r) (r.subst₁ e) R :=
  proof_agreeAt_observeD16 hW1 e r hf hR

/-! ## What the safety of a first step gives -/

/-- A safe thread tree that starts with an `observe` of a functional family: the state has a part
in the family. -/
theorem safeRet_observe_invD16 {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} (hf : 𝓟.Functional) {X : Type}
    [Nominal 𝔸 X] {κ : I.ty A → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRetRev I.Mt T.sem D (Tree.thrF (Tree.bind (I.observe A 𝓟) κ)) p) :
    ∃ e : I.ty A, p.1 ∈ SepAlg.star (𝓟.sat e) Set.univ :=
  proof_safeRet_observe_invD16 hf hs

/-- A safe thread tree that starts with an action: the action does not fault from the state of
the part alone. -/
theorem safeRet_act_invD16 {f : S.EOp} {a : I.ty (S.esrc f)} {X : Type} [Nominal 𝔸 X]
    {κ : I.ty (S.etrg f) → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRetRev I.Mt T.sem D (Tree.thrF (Tree.bind (I.act f a) κ)) p) :
    I.mach.step ⟨f, a⟩ p.1 ≠ none :=
  proof_safeRet_act_invD16 hs

/-! ## Two steps and one continuation -/

theorem bind_twoD16 {X₁ X₂ Y : Type} (t₁ : I.T X₁) (t₂ : I.T X₂) (K : X₁ × X₂ → T.Tr Y) :
    Tree.bind (Tree.thrF t₁) (fun x => Tree.bind (Tree.thrF t₂) fun y => K (x, y)) =
      Tree.bind (Tree.thrF (Tree.bind t₁ fun x => Tree.bind t₂ fun y => Tree.ret (x, y))) K :=
  proof_bind_twoD16 t₁ t₂ K

theorem bind_two'D16 {X₁ X₂ Y : Type} (t₁ : I.T X₁) (t₂ : I.T X₂) (K : X₁ × X₂ → T.Tr Y) :
    Tree.bind (Tree.thrF t₂) (fun y => Tree.bind (Tree.thrF t₁) fun x => K (x, y)) =
      Tree.bind (Tree.thrF (Tree.bind t₂ fun y => Tree.bind t₁ fun x => Tree.ret (x, y))) K :=
  proof_bind_two'D16 t₁ t₂ K

theorem supports_twoD16 {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂] {t₁ : I.T X₁} {t₂ : I.T X₂}
    {D : Finset 𝔸} (h₁ : Supports (↑D : Set 𝔸) t₁) (h₂ : Supports (↑D : Set 𝔸) t₂) :
    Supports (↑D : Set 𝔸)
      (Tree.bind t₁ fun x => Tree.bind t₂ fun y => (Tree.ret (x, y) : I.T (X₁ × X₂))) :=
  proof_supports_twoD16 h₁ h₂

theorem supports_two'D16 {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂] {t₁ : I.T X₁} {t₂ : I.T X₂}
    {D : Finset 𝔸} (h₁ : Supports (↑D : Set 𝔸) t₁) (h₂ : Supports (↑D : Set 𝔸) t₂) :
    Supports (↑D : Set 𝔸)
      (Tree.bind t₂ fun y => Tree.bind t₁ fun x => (Tree.ret (x, y) : I.T (X₁ × X₂))) :=
  proof_supports_two'D16 h₁ h₂

/-- The continuation after two steps is supported by the names known. -/
theorem funSupports_ccont₂D16 {A B : S.Ty} {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂]
    (r : CTmD16 T (B :: A :: Γ) l .reg) (γ : I.env Γ) (j₁ : X₁ → I.ty A) (j₂ : X₂ → I.ty B)
    (hj₁ : ∀ (π : FinPerm 𝔸) x, j₁ (π • x) = π • j₁ x)
    (hj₂ : ∀ (π : FinPerm 𝔸) x, j₂ (π • x) = π • j₂ x) {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    FunSupports (↑D : Set 𝔸)
      fun p : X₁ × X₂ => r.den (((γ, j₁ p.1), j₂ p.2) : I.env (B :: A :: Γ)) :=
  proof_funSupports_ccont₂D16 r γ j₁ j₂ hj₁ hj₂ hD

theorem den_lam_applyD16 {A : S.Ty} (r : CTmD16 T (A :: Γ) l .reg) (γ : I.env Γ) (a : I.ty A) :
    (CTmD16.lam r).den γ a = r.den (γ, a) :=
  proof_den_lam_applyD16 r γ a

/-- The tree of a region with its two newest variables in the other order. -/
theorem den_swapD16 {A B : S.Ty} (r : CTmD16 T (B :: A :: Γ) l .reg) (γ : I.env Γ) (a : I.ty A)
    (b : I.ty B) : (r.ren Ren.swap).den (((γ, b), a) : I.env (A :: B :: Γ)) = r.den ((γ, a), b) := by
  rw [CTmD16.den_ren, ModelD16.renEnv_swap]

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
theorem agreeAt_observeDiscard (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} (P : AssnD16 I (A :: Γ))
    {R : CAssnD16 T Γ} (r : CTmD16 T Γ l .reg) : AgreeAtD16 (.observe A P r.wk) r R :=
  proof_agreeAt_observeDiscard hW1 P r

end Ref

end SSA
