module

public import Silmaril.SSA.IndexedLambdaSSA.Substitution.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.InstructionMap.Thms
public import Silmaril.SSA.Isotope.Institution.Relational.LetIter.Thms
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Substitution
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Structural

/-! # Expansion commutes with simultaneous substitution and relabelling -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA

open Silmaril.Isotope

universe u v w
variable {p : Profile} {Φ : Type u} {ν : Type v} {Ψ : Type w} {n m : Nat}

section Expr

@[simp] theorem Expr.expand_rename (ρ : Nat → Nat) (a : Expr p Φ) :
    (a.rename ρ).expand = a.expand.rename ρ :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.expr_rename ρ a

@[simp] theorem Expr.expand_subst (σ : Nat → Expr p Φ) (a : Expr p Φ) :
    (a.subst σ).expand = a.expand.subst (fun i => (σ i).expand) :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.expr_subst σ a

@[simp] theorem Expr.expand_mapInstr (f : Φ → Ψ) (a : Expr p Φ) :
    (a.mapInstr f).expand = a.expand.mapInstr f :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.expr_mapInstr f a

end Expr

section Region

@[simp] theorem Region.expand_rename (ρ : Nat → Nat) (a : Region p Φ) :
    (a.rename ρ).expand = a.expand.renameVars ρ :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.region_rename ρ a

@[simp] theorem Region.expand_subst (σ : Nat → Expr p Φ) (a : Region p Φ) :
    (a.subst σ).expand = a.expand.substVars (fun i => (σ i).expand) :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.region_subst σ a

@[simp] theorem Region.expand_mapInstr (f : Φ → Ψ) (a : Region p Φ) :
    (a.mapInstr f).expand = a.expand.mapInstr f :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.region_mapInstr f a

end Region

section Iter

open LetIter.LocallyNameless (Tm)

@[simp] theorem Iter.expand_rename (ρ : Fin n → Fin m) (a : Iter p ν Φ n) :
    (a.rename ρ).expand = a.expand.rename ρ :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.iter_rename ρ a

@[simp] theorem Iter.expand_subst (σ : Fin n → Iter p ν Φ m) (a : Iter p ν Φ n) :
    (a.subst σ).expand = a.expand.bsubst (fun i => (σ i).expand) :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.iter_subst σ a

@[simp] theorem Iter.expand_mapInstr (f : Φ → Ψ) (a : Iter p ν Φ n) :
    (a.mapInstr f).expand = a.expand.mapInstr f :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.iter_mapInstr f a

end Iter

@[simp] theorem Region.expand_lsubst (σ : Nat → Region p Φ) (r : Region p Φ) :
    (r.lsubst σ).expand = r.expand.lsubst (fun i => (σ i).expand) :=
  Region.expand_quote p _

@[simp] theorem Iter.expand_fsubst [DecidableEq ν] (x : ν) (s a : Iter p ν Φ n) :
    (Iter.fsubst x s a).expand = LetIter.LocallyNameless.Tm.fsubst x s.expand a.expand :=
  Iter.expand_quote p _

variable {τ : Type*} [TypeFormers τ] [HasTy Φ τ] [HasTy Ψ τ]

section Expr

variable {Γ Δ : List τ}

theorem Expr.Typed.rename {ρ : Nat → Nat} (s : Isotope.SSA.Ren Γ Δ ρ)
    {t : Expr p Φ} {A : τ} (h : Expr.Typed Γ t A) :
    Expr.Typed Δ (t.rename ρ) A :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.exprTyped_rename s h

theorem Expr.Typed.subst {σ : Nat → Expr p Φ} (s : Expr.TypedSub Γ Δ σ)
    {t : Expr p Φ} {A : τ} (h : Expr.Typed Γ t A) :
    Expr.Typed Δ (t.subst σ) A :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.exprTyped_subst s h

theorem Expr.Typed.mapInstr {f : Φ → Ψ} (s : LambdaSSA.InstructionMap.PreservesTypes (τ := τ) f)
    {t : Expr p Φ} {A : τ} (h : Expr.Typed Γ t A) :
    Expr.Typed Γ (t.mapInstr f) A :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.exprTyped_mapInstr s h

end Expr

section Region

variable {Γ Δ : List τ}

theorem Region.Typed.rename {ρ : Nat → Nat} (s : Isotope.SSA.Ren Γ Δ ρ)
    {t : Region p Φ} {L : List τ} (h : Region.Typed Γ t L) :
    Region.Typed Δ (t.rename ρ) L :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.regionTyped_rename s h

theorem Region.Typed.subst {σ : Nat → Expr p Φ} (s : Expr.TypedSub Γ Δ σ)
    {t : Region p Φ} {L : List τ} (h : Region.Typed Γ t L) :
    Region.Typed Δ (t.subst σ) L :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.regionTyped_subst s h

theorem Region.Typed.mapInstr {f : Φ → Ψ} (s : LambdaSSA.InstructionMap.PreservesTypes (τ := τ) f)
    {t : Region p Φ} {L : List τ} (h : Region.Typed Γ t L) :
    Region.Typed Γ (t.mapInstr f) L :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.regionTyped_mapInstr s h

end Region

section Iter

variable [DecidableEq ν] {Γ : Ctx ν τ} {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}

theorem Iter.Typed.rename {ρ : Fin n → Fin m} (s : BoundCtx.Ren β δ ρ)
    {t : Iter p ν Φ n} {A : τ} (h : Iter.Typed Γ β t A) :
    Iter.Typed Γ δ (t.rename ρ) A :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.iterTyped_rename s h

theorem Iter.Typed.subst {σ : Fin n → Iter p ν Φ m} (s : Iter.TypedSub Γ β δ σ)
    {t : Iter p ν Φ n} {A : τ} (h : Iter.Typed Γ β t A) :
    Iter.Typed Γ δ (t.subst σ) A :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.iterTyped_subst s h

theorem Iter.Typed.mapInstr {f : Φ → Ψ} (s : LambdaSSA.InstructionMap.PreservesTypes (τ := τ) f)
    {t : Iter p ν Φ n} {A : τ} (h : Iter.Typed Γ β t A) :
    Iter.Typed Γ β (t.mapInstr f) A :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.iterTyped_mapInstr s h

end Iter

theorem Region.Typed.lsubst {Γ L K : List τ} {σ : Nat → Region p Φ} {r : Region p Φ}
    (h : Region.Typed Γ r L) (hs : ∀ ⦃i A⦄, L[i]? = some A → Region.Typed (A :: Γ) (σ i) K) :
    Region.Typed Γ (r.lsubst σ) K :=
  Region.typed_quote p (h.expand.lsubst (fun _ _ hi => (hs hi).expand))

end Silmaril.SSA.IndexedLambdaSSA
