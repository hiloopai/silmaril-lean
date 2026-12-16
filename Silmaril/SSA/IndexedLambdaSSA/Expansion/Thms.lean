module

public import Silmaril.SSA.IndexedLambdaSSA.Defs

/-! # Exact binary retractions -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA

open Silmaril.Isotope IndexedProducts

universe u v

variable {Φ : Type u} {ν : Type v} {n : Nat} (p : Profile)

private theorem cases_one {X : Type u} (x : X) (xs : Fin 1 → X) :
    Fin.cases (motive := fun _ => X) x xs (1 : Fin 2) = xs 0 := rfl

@[simp] theorem Expr.expand_quote (t : LambdaSSA.Tm Φ) : (quote p t).expand = t := by
  induction t <;> simp_all [quote, expand, fold, tag, dispatch, cases_one]

@[simp] theorem Region.expand_quote (r : LambdaSSA.Region Φ) : (quote p r).expand = r := by
  induction r <;> simp_all [quote, expand, dispatch, cases_one]

@[simp] theorem Iter.expand_quote (t : LetIter.LocallyNameless.Tm ν Φ n) :
    (quote p t).expand = t := by
  induction t <;> simp_all [quote, expand, fold, tag, dispatch, cases_one]

def Expr.presentation : Split (Expr p Φ) (LambdaSSA.Tm Φ) :=
  ⟨expand, quote p, expand_quote p⟩

def Region.presentation : Split (Region p Φ) (LambdaSSA.Region Φ) :=
  ⟨expand, quote p, expand_quote p⟩

def Iter.presentation : Split (Iter p ν Φ n) (LetIter.LocallyNameless.Tm ν Φ n) :=
  ⟨expand, quote p, expand_quote p⟩

end Silmaril.SSA.IndexedLambdaSSA
