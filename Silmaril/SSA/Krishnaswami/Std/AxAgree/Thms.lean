module

public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Std.AxAgree

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/AxAgree.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Γ : Ctx sig} {k : sig.LTy}

/-- The family of `l ↦ −`, for `l` under one more variable. -/
theorem fam_ptAny_wk' {A : sig.Ty} (l : Tm sig .pure Γ (.base .loc)) (γ : (model 𝔸).env Γ)
    (a : (model 𝔸).ty A) :
    ((ptAny (𝔸 := 𝔸) (l.wk (B := A))).wk (A := .unit)).fam ((γ, a) : (model 𝔸).env (A :: Γ)) =
      ptAnyF ((model 𝔸).val l γ) :=
  proof_fam_ptAny_wk' l γ a

/-- The family of `x. l ↦ x`. -/
theorem fam_pt_val (l : Tm sig .pure Γ (.base .loc)) (γ : (model 𝔸).env Γ) :
    (pt (𝔸 := 𝔸) (l.wk (B := (.base SBase.val : sig.Ty))) (.var .z)).fam γ = ptValF ((model 𝔸).val l γ) :=
  proof_fam_pt_val l γ

/-- The family of `x ↦ w` at a new location `x`, under a variable that it does not use. -/
theorem fam_pt_new (w : Tm sig .pure Γ (.base .val)) (γ : (model 𝔸).env Γ) (x : 𝔸) :
    ((pt (𝔸 := 𝔸) (.var .z) (w.wk (B := (.base SBase.loc : sig.Ty)))).wk (A := .unit)).fam
      ((γ, x) : (model 𝔸).env (.base .loc :: Γ)) = ptF x ((model 𝔸).val w γ) :=
  proof_fam_pt_new w γ x

theorem supports_bind' {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {D : Finset 𝔸}
    {t : (model 𝔸).T X} {κ : X → (model 𝔸).T Y} (ht : Supports (↑D : Set 𝔸) t)
    (hκ : FunSupports (↑D : Set 𝔸) κ) : Supports (↑D : Set 𝔸) (Tree.bind t κ) :=
  proof_supports_bind' ht hκ

/-- The names known support an action at a value of the environment. -/
theorem supports_actD (f : SEOp) (v : Tm sig .pure Γ (sig.esrc f)) (γ : (model 𝔸).env Γ)
    {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    Supports (↑D : Set 𝔸) ((model 𝔸).act f ((model 𝔸).val v γ)) :=
  proof_supports_actD f v γ hD

/-- The names known support a `write` of values of the environment. -/
theorem supports_writeD (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val))
    (γ : (model 𝔸).env Γ) {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    Supports (↑D : Set 𝔸)
      ((model 𝔸).act SEOp.write ((model 𝔸).val l γ, (model 𝔸).val w γ)) :=
  proof_supports_writeD l w γ hD

/-- The names known support the havoc of a cell of the environment. -/
theorem supports_havocD (l : Tm sig .pure Γ (.base .loc)) (γ : (model 𝔸).env Γ)
    {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    Supports (↑D : Set 𝔸) ((model 𝔸).havocT (ptAnyF ((model 𝔸).val l γ))) :=
  proof_supports_havocD l γ hD

theorem mem_of_val (l : Tm sig .pure Γ (.base .loc)) (γ : (model 𝔸).env Γ) {D : Finset 𝔸}
    (hD : supp γ ⊆ D) : (model 𝔸).val l γ ∈ D :=
  proof_mem_of_val l γ hD

theorem funSupports_const {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {D : Finset 𝔸}
    {t : (thr 𝔸).Tr Y} (ht : Supports (↑D : Set 𝔸) t) :
    FunSupports (↑D : Set 𝔸) fun _ : X => t :=
  proof_funSupports_const ht

theorem supports_denD (r : CTm (thr 𝔸) Γ k .reg) (γ : (model 𝔸).env Γ) {D : Finset 𝔸}
    (hD : supp γ ⊆ D) : Supports (↑D : Set 𝔸) (r.den γ) :=
  proof_supports_denD r γ hD

/-! ## The axioms: two trees of the model that agree, before one continuation -/

/-- **The heap equations, as two trees of the model before one continuation.**  For each instance
of a heap rule, the trees of the two sides are two trees of the model that agree along frames at
the state of each part of the precondition, before one continuation. -/
theorem agreeAt_ax {L : LTyR (thr 𝔸).parts Γ k} {s s' : CTm (thr 𝔸) Γ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : ax 𝔸 L s s' P) : AgreeAt s s' P :=
  proof_agreeAt_ax h

end Std

end SSA
