module

public import Silmaril.SSA.IndexedLambdaSSA.Typing.Defs
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Typing

/-! # Expansion and quotation preserve exact typing -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA

open Silmaril.Isotope

universe u v w

variable {p : Profile} {Φ : Type u} {ν : Type v} {τ : Type w} [TypeFormers τ] [HasTy Φ τ]

section Expr
variable {Γ : List τ} {B : τ}

theorem Expr.Typed.expand {t : Expr p Φ} (h : Expr.Typed Γ t B) :
    LambdaSSA.Tm.HasType Γ t.expand B :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.expandExpr h

theorem Expr.typed_quote (p : Profile) {t : LambdaSSA.Tm Φ} (h : LambdaSSA.Tm.HasType Γ t B) :
    Expr.Typed Γ (Expr.quote p t) B :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.quoteExpr p h

end Expr

section Region
variable {Γ : List τ} {L : List τ}

theorem Region.Typed.expand {t : Region p Φ} (h : Region.Typed Γ t L) :
    LambdaSSA.Region.HasType Γ t.expand L :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.expandRegion h

theorem Region.typed_quote (p : Profile) {t : LambdaSSA.Region Φ} (h : LambdaSSA.Region.HasType Γ t L) :
    Region.Typed Γ (Region.quote p t) L :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.quoteRegion p h

end Region

section Iter
open LetIter.LocallyNameless (Tm HasType)

variable [DecidableEq ν] {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {B : τ}

theorem Iter.Typed.expand {t : Iter p ν Φ n} (h : Iter.Typed Γ β t B) :
    HasType Φ Γ β t.expand B :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.expandIter h

theorem Iter.typed_quote (p : Profile) {t : Tm ν Φ n} (h : HasType Φ Γ β t B) :
    Iter.Typed Γ β (Iter.quote p t) B :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.quoteIter p h

end Iter

end Silmaril.SSA.IndexedLambdaSSA
