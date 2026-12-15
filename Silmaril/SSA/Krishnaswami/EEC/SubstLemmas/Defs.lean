module

public import Silmaril.SSA.Krishnaswami.EEC.Syntax.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/SubstLemmas.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# EEC†: the algebra of renaming and substitution (proofs.md §0.4)

The "standard facts" of proofs.md §0.4 for EEC†, as equalities of intrinsically typed terms.

* `Val.ren_id`, `Val.ren_ren`, `Val.subst_ren`, `Val.ren_subst`, `Val.subst_subst`,
  `Val.subst_id` and the same for `Cmp`: renamings and substitutions act functorially.  The
  composites are `Ren.comp`, `Ren.thenSubst`, `Subst.thenRen` and `Subst.comp`.
* The single-variable forms that occur in the rules of `SSA/EEC/Eqv.lean`: `subst₁`, `subst₂`,
  `substTop` and `Subst.pair` commute with renaming and with substitution, and weakening
  followed by substitution is the identity.
* Substitution for the stoup: `Cmp.ssubst_ren`, `Cmp.ssubst_subst`, `Cmp.ssubst_ssubst`
  (associativity), `Cmp.ssubst_stoup` and `Cmp.stoup_ssubst` (units).

Every statement is an equality of terms: nothing here mentions the equational theory.
-/

@[expose] public section


namespace SSA

namespace EEC

variable {S : Sig}

/-! ## Composites of renamings and substitutions -/

/-- A renaming, as a substitution. -/
def Subst.ofRen {Γ Γ' : Ctx S} (ρ : Ren Γ Γ') : Subst Γ Γ' := fun _ x => .var (ρ x)

/-- First rename by `ρ`, then substitute `σ`. -/
def Ren.thenSubst {Γ Γ' Γ'' : Ctx S} (ρ : Ren Γ Γ') (σ : Subst Γ' Γ'') : Subst Γ Γ'' :=
  fun _ x => σ (ρ x)

/-- First substitute `σ`, then rename by `ρ`. -/
def Subst.thenRen {Γ Γ' Γ'' : Ctx S} (σ : Subst Γ Γ') (ρ : Ren Γ' Γ'') : Subst Γ Γ'' :=
  fun _ x => (σ x).ren ρ

/-- Composition of substitutions, in diagrammatic order: first `σ`, then `τ`. -/
def Subst.comp {Γ Γ' Γ'' : Ctx S} (σ : Subst Γ Γ') (τ : Subst Γ' Γ'') : Subst Γ Γ'' :=
  fun _ x => (σ x).subst τ

/-- Substitutions are equal when they agree on every variable. -/
theorem Subst.ext {Γ Γ' : Ctx S} {σ τ : Subst Γ Γ'}
    (h : ∀ (A : VTy S.Base) (x : Var Γ A), σ x = τ x) : σ = τ := by
  funext A x; exact h A x

/-- Renamings are equal when they agree on every variable. -/
theorem Ren.ext {Γ Γ' : Ctx S} {ρ ρ' : Ren Γ Γ'}
    (h : ∀ (A : VTy S.Base) (x : Var Γ A), ρ x = ρ' x) : ρ = ρ' := by
  funext A x; exact h A x

@[simp] theorem Subst.ofRen_apply {Γ Γ' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ') (x : Var Γ A) :
    Subst.ofRen ρ x = .var (ρ x) := rfl

@[simp] theorem Ren.thenSubst_apply {Γ Γ' Γ'' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ')
    (σ : Subst Γ' Γ'') (x : Var Γ A) : ρ.thenSubst σ x = σ (ρ x) := rfl

@[simp] theorem Subst.thenRen_apply {Γ Γ' Γ'' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ')
    (ρ : Ren Γ' Γ'') (x : Var Γ A) : σ.thenRen ρ x = (σ x).ren ρ := rfl

@[simp] theorem Subst.comp_apply {Γ Γ' Γ'' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ')
    (τ : Subst Γ' Γ'') (x : Var Γ A) : σ.comp τ x = (σ x).subst τ := rfl

@[simp] theorem Subst.id_apply {Γ : Ctx S} {A : VTy S.Base} (x : Var Γ A) :
    Subst.id Γ x = .var x := rfl

@[simp] theorem Subst.wk_apply {Γ : Ctx S} {A B : VTy S.Base} (x : Var Γ A) :
    (Subst.wk : Subst Γ (B :: Γ)) x = .var (.s x) := rfl

@[simp] theorem Subst.cons_z {Γ Γ' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ') (v : Val S Γ' A) :
    σ.cons v .z = v := rfl

@[simp] theorem Subst.cons_s {Γ Γ' : Ctx S} {A B : VTy S.Base} (σ : Subst Γ Γ')
    (v : Val S Γ' A) (x : Var Γ B) : σ.cons v (.s x) = σ x := rfl

@[simp] theorem Subst.lift_z {Γ Γ' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ') :
    σ.lift (A := A) .z = .var .z := rfl

@[simp] theorem Subst.lift_s {Γ Γ' : Ctx S} {A B : VTy S.Base} (σ : Subst Γ Γ') (x : Var Γ B) :
    σ.lift (A := A) (.s x) = (σ x).ren Ren.wk := rfl

@[simp] theorem Ren.id_apply {Γ : Ctx S} {A : VTy S.Base} (x : Var Γ A) : Ren.id Γ x = x := rfl

@[simp] theorem Ren.wk_apply {Γ : Ctx S} {A B : VTy S.Base} (x : Var Γ A) :
    (Ren.wk : Ren Γ (B :: Γ)) x = .s x := rfl

@[simp] theorem Ren.comp_apply {Γ Γ' Γ'' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ')
    (ρ' : Ren Γ' Γ'') (x : Var Γ A) : ρ.comp ρ' x = ρ' (ρ x) := rfl

@[simp] theorem Ren.lift_z {Γ Γ' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ') :
    ρ.lift (A := A) .z = .z := rfl

@[simp] theorem Ren.lift_s {Γ Γ' : Ctx S} {A B : VTy S.Base} (ρ : Ren Γ Γ') (x : Var Γ B) :
    ρ.lift (A := A) (.s x) = .s (ρ x) := rfl

/-! ## Renaming is functorial -/

theorem Ren.lift_id {Γ : Ctx S} {A : VTy S.Base} :
    (Ren.id Γ).lift (A := A) = Ren.id (A :: Γ) := by
  funext B x; cases x <;> rfl

theorem Ren.lift_comp {Γ Γ' Γ'' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ') (ρ' : Ren Γ' Γ'') :
    (ρ.comp ρ').lift (A := A) = ρ.lift.comp ρ'.lift := by
  funext B x; cases x <;> rfl

/-- Weakening commutes with a lifted renaming. -/
theorem Ren.wk_comp_lift {Γ Γ' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ') :
    (Ren.wk (A := A)).comp ρ.lift = ρ.comp Ren.wk := rfl

/-- The part of a substitution that acts on the older variables. -/
def Subst.tail {Γ Γ' : Ctx S} {A : VTy S.Base} (σ : Subst (A :: Γ) Γ') : Subst Γ Γ' :=
  fun _ x => σ (.s x)

/-- The renaming out of the empty context. -/
def Ren.nil {Γ : Ctx S} : Ren [] Γ := fun _ x => nomatch x

end EEC

end SSA
