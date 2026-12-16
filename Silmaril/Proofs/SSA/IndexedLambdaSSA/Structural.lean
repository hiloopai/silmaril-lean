module

public import Silmaril.SSA.IndexedLambdaSSA.Substitution.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.InstructionMap.Thms
public import Silmaril.SSA.Isotope.Institution.Relational.LetIter.Thms

/-! # Preservation of raw typing under structural operations -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA

open Silmaril.SSA.IndexedLambdaSSA
open Silmaril.Isotope

universe u v w

variable {p : Profile} {Φ : Type u} {ν : Type v} {τ : Type w} [TypeFormers τ] [HasTy Φ τ]

variable {Ψ : Type*} [HasTy Ψ τ]

section Expr

variable {Γ Δ : List τ}

theorem exprTyped_rename {ρ : Nat → Nat} (s : Isotope.SSA.Ren Γ Δ ρ)
    {t : Expr p Φ} {A : τ} (h : Expr.Typed Γ t A) :
    Expr.Typed Δ (t.rename ρ) A := by
  induction h generalizing Δ ρ with
  | var h => exact .var (s h)
  | op _ ha => exact .op (ha s)
  | let₁ _ _ ha hb => exact .let₁ (ha s) (hb (Isotope.SSA.Ren.lift s _))
  | tuple A _ ih => exact .tuple A (fun j => ih j s)
  | get A _ ih => exact .get A (ih s)
  | inj A _ ih => exact .inj A (ih s)
  | split _ _ ha hb => exact .split (ha s) (hb (Isotope.SSA.Ren.lift (Isotope.SSA.Ren.lift s _) _))
  | matchSum A _ _ ha hb => exact .matchSum A (ha s) (fun j => hb j (Isotope.SSA.Ren.lift s _))

private theorem expr_up_typed {σ : Nat → Expr p Φ} (s : Expr.TypedSub Γ Δ σ) (A : τ) :
    Expr.TypedSub (A :: Γ) (A :: Δ) (Expr.up σ) := by
  intro i B h
  cases i with
  | zero => exact .var (Option.some.inj h ▸ rfl)
  | succ i => exact exprTyped_rename (Isotope.SSA.Ren.wk Δ A) (s h)

theorem exprTyped_subst {σ : Nat → Expr p Φ} (s : Expr.TypedSub Γ Δ σ)
    {t : Expr p Φ} {A : τ} (h : Expr.Typed Γ t A) :
    Expr.Typed Δ (t.subst σ) A := by
  induction h generalizing Δ σ with
  | var h => exact s h
  | op _ ha => exact .op (ha s)
  | let₁ _ _ ha hb => exact .let₁ (ha s) (hb (expr_up_typed s _))
  | tuple A _ ih => exact .tuple A (fun j => ih j s)
  | get A _ ih => exact .get A (ih s)
  | inj A _ ih => exact .inj A (ih s)
  | split _ _ ha hb => exact .split (ha s) (hb (expr_up_typed (expr_up_typed s _) _))
  | matchSum A _ _ ha hb => exact .matchSum A (ha s) (fun j => hb j (expr_up_typed s _))

theorem exprTyped_mapInstr {f : Φ → Ψ} (s : LambdaSSA.InstructionMap.PreservesTypes (τ := τ) f)
    {t : Expr p Φ} {A : τ} (h : Expr.Typed Γ t A) :
    Expr.Typed Γ (t.mapInstr f) A := by
  induction h with
  | var h => exact .var h
  | @op _ g _ _ ha =>
    rw [← s.target g]
    exact .op (by rw [s.source]; exact ha)
  | let₁ _ _ ha hb => exact .let₁ ha hb
  | tuple A _ ih => exact .tuple A (fun j => ih j)
  | get A _ ih => exact .get A ih
  | inj A _ ih => exact .inj A ih
  | split _ _ ha hb => exact .split ha hb
  | matchSum A _ _ ha hb => exact .matchSum A ha (fun j => hb j)

end Expr

section Region

variable {Γ Δ : List τ}

theorem regionTyped_rename {ρ : Nat → Nat} (s : Isotope.SSA.Ren Γ Δ ρ)
    {t : Region p Φ} {L : List τ} (h : Region.Typed Γ t L) :
    Region.Typed Δ (t.rename ρ) L := by
  induction h generalizing Δ ρ with
  | br hl ha => exact .br hl (exprTyped_rename s ha)
  | let₁ ha _ ih => exact .let₁ (exprTyped_rename s ha) (ih (Isotope.SSA.Ren.lift s _))
  | split ha _ ih => exact .split (exprTyped_rename s ha) (ih (Isotope.SSA.Ren.lift (Isotope.SSA.Ren.lift s _) _))
  | matchSum A ha _ ih => exact .matchSum A (exprTyped_rename s ha) (fun j => ih j (Isotope.SSA.Ren.lift s _))
  | cfg R _ _ he hb => exact .cfg R (he s) (fun j => hb j (Isotope.SSA.Ren.lift s _))

theorem regionTyped_subst {σ : Nat → Expr p Φ} (s : Expr.TypedSub Γ Δ σ)
    {t : Region p Φ} {L : List τ} (h : Region.Typed Γ t L) :
    Region.Typed Δ (t.subst σ) L := by
  induction h generalizing Δ σ with
  | br hl ha => exact .br hl (exprTyped_subst s ha)
  | let₁ ha _ ih => exact .let₁ (exprTyped_subst s ha) (ih (expr_up_typed s _))
  | split ha _ ih => exact .split (exprTyped_subst s ha) (ih (expr_up_typed (expr_up_typed s _) _))
  | matchSum A ha _ ih => exact .matchSum A (exprTyped_subst s ha) (fun j => ih j (expr_up_typed s _))
  | cfg R _ _ he hb => exact .cfg R (he s) (fun j => hb j (expr_up_typed s _))

theorem regionTyped_mapInstr {f : Φ → Ψ} (s : LambdaSSA.InstructionMap.PreservesTypes (τ := τ) f)
    {t : Region p Φ} {L : List τ} (h : Region.Typed Γ t L) :
    Region.Typed Γ (t.mapInstr f) L := by
  induction h with
  | br hl ha => exact .br hl (exprTyped_mapInstr s ha)
  | let₁ ha _ ih => exact .let₁ (exprTyped_mapInstr s ha) ih
  | split ha _ ih => exact .split (exprTyped_mapInstr s ha) ih
  | matchSum A ha _ ih => exact .matchSum A (exprTyped_mapInstr s ha) (fun j => ih j)
  | cfg R _ _ he hb => exact .cfg R he (fun j => hb j)

end Region

section Iter

variable [DecidableEq ν] {Γ : Ctx ν τ} {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}

theorem iterTyped_rename {ρ : Fin n → Fin m} (s : BoundCtx.Ren β δ ρ)
    {t : Iter p ν Φ n} {A : τ} (h : Iter.Typed Γ β t A) :
    Iter.Typed Γ δ (t.rename ρ) A := by
  induction h generalizing m with
  | fv h => exact .fv h
  | @bv n i β => exact s i ▸ .bv
  | iter _ _ ha hb => exact .iter (ha s) (hb (BoundCtx.Ren.up s _))
  | op _ ha => exact .op (ha s)
  | let₁ _ _ ha hb => exact .let₁ (ha s) (hb (BoundCtx.Ren.up s _))
  | tuple A _ ih => exact .tuple A (fun j => ih j s)
  | get A _ ih => exact .get A (ih s)
  | inj A _ ih => exact .inj A (ih s)
  | split _ _ ha hb => exact .split (ha s) (hb (BoundCtx.Ren.up (BoundCtx.Ren.up s _) _))
  | matchSum A _ _ ha hb => exact .matchSum A (ha s) (fun j => hb j (BoundCtx.Ren.up s _))

private theorem iter_up_typed {σ : Fin n → Iter p ν Φ m}
    (s : Iter.TypedSub Γ β δ σ) (A : τ) :
    Iter.TypedSub Γ (β.snoc A) (δ.snoc A) (Iter.up σ) :=
  Fin.cases .bv (fun i => iterTyped_rename (BoundCtx.Ren.succ δ A) (s i))

theorem iterTyped_subst {σ : Fin n → Iter p ν Φ m} (s : Iter.TypedSub Γ β δ σ)
    {t : Iter p ν Φ n} {A : τ} (h : Iter.Typed Γ β t A) :
    Iter.Typed Γ δ (t.subst σ) A := by
  induction h generalizing m with
  | fv h => exact .fv h
  | @bv n i β => exact s i
  | iter _ _ ha hb => exact .iter (ha s) (hb (iter_up_typed s _))
  | op _ ha => exact .op (ha s)
  | let₁ _ _ ha hb => exact .let₁ (ha s) (hb (iter_up_typed s _))
  | tuple A _ ih => exact .tuple A (fun j => ih j s)
  | get A _ ih => exact .get A (ih s)
  | inj A _ ih => exact .inj A (ih s)
  | split _ _ ha hb => exact .split (ha s) (hb (iter_up_typed (iter_up_typed s _) _))
  | matchSum A _ _ ha hb => exact .matchSum A (ha s) (fun j => hb j (iter_up_typed s _))

theorem iterTyped_mapInstr {f : Φ → Ψ} (s : LambdaSSA.InstructionMap.PreservesTypes (τ := τ) f)
    {t : Iter p ν Φ n} {A : τ} (h : Iter.Typed Γ β t A) :
    Iter.Typed Γ β (t.mapInstr f) A := by
  induction h with
  | fv h => exact .fv h
  | @bv n i β => exact .bv
  | iter _ _ ha hb => exact .iter ha hb
  | @op _ g _ _ _ ha =>
    rw [← s.target g]
    exact .op (by rw [s.source]; exact ha)
  | let₁ _ _ ha hb => exact .let₁ ha hb
  | tuple A _ ih => exact .tuple A (fun j => ih j)
  | get A _ ih => exact .get A ih
  | inj A _ ih => exact .inj A ih
  | split _ _ ha hb => exact .split ha hb
  | matchSum A _ _ ha hb => exact .matchSum A ha (fun j => hb j)

end Iter

end Silmaril.Proofs.SSA.IndexedLambdaSSA
