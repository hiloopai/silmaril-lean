module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Defs
public import Silmaril.Prelude.DeBruijn
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Basic

/-! # Simple typing on binary lambda terms

The rules are Var, Abs and App of Grygiel and Lescanne,
[*Counting Terms in the Binary Lambda Calculus*, Appendix A](https://arxiv.org/abs/1401.0379v1).
Contexts are stored innermost first and indices start at zero, as in `BinaryLambda.Term`.
-/

@[expose] public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC

open Cslib.LambdaCalculus.LocallyNameless.Stlc (Ty)

/-- Simple typing of an unannotated BLC term in a context of base and arrow types. -/
inductive HasType {Base : Type} : List (Ty Base) → Term → Ty Base → Prop where
  | var {Γ index A} : Γ[index]? = some A → HasType Γ (.var index) A
  | lam {Γ body A B} : HasType (A :: Γ) body B → HasType Γ (.lam body) (.arrow A B)
  | app {Γ fn arg A B} : HasType Γ fn (.arrow A B) → HasType Γ arg A → HasType Γ (.app fn arg) B

/-- Appendix A typability. Instantiate `Base` with `Nat` for countably many type variables. -/
def Typable (Base : Type) (term : Term) : Prop := ∃ Γ A, HasType (Base := Base) Γ term A

/-- Typability in the empty context, for closed BLC programs. -/
def ClosedTypable (Base : Type) (term : Term) : Prop := ∃ A, HasType (Base := Base) [] term A

/-- Rename free indices, lifting the renaming through every binder. -/
def rename (ρ : Nat → Nat) : Term → Term
  | .var i => .var (ρ i)
  | .lam body => .lam (rename (DeBruijn.lift ρ) body)
  | .app fn arg => .app (rename ρ fn) (rename ρ arg)

/-- Substitute for index `k` and remove its context entry. The replacement lives in
the result context and is shifted when descending under a binder. -/
def substAt : Term → Nat → Term → Term
  | .var i, k, arg => if i < k then .var i else if i = k then arg else .var (i - 1)
  | .lam body, k, arg => .lam (substAt body (k + 1) (rename Nat.succ arg))
  | .app fn arg, k, replacement => .app (substAt fn k replacement) (substAt arg k replacement)

end Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC
