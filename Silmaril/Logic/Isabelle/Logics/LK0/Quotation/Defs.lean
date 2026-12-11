module

public import Silmaril.Logic.Isabelle.Logics.LK0.FirstOrder.Defs
public import Silmaril.Logic.Isabelle.Logics.FOL.Quotation.Defs
public import Silmaril.Logic.Isabelle.Logics.Sequents.Quotation.Defs

/-! # Shared Isabelle binder syntax and ordered sequents for LK0 and LK -/

namespace Silmaril.Logic.Isabelle.Logics.LK0.Quotation

/-- An individual-to-formula abstraction for the argument of The. -/
public structure Predicate (k : ℕ) where
  body : Formula (k + 1)

@[expose] public def description {k : ℕ} (p : Predicate k) : Term k := .the p.body

public meta section

open Lean Isabelle.Quotation

scoped macro:10 &"THE" x:ident " :: " ty:isaType ". " p:isaExpr:10 : isaExpr =>
  `(isaExpr| The (λ $x :: $ty. $p))

private def atom (x : Ident) : MacroM Lean.Term :=
  match x.getId.eraseMacroScopes with
  | `False => `(LK0.Expr.bot)
  | `True => `((LK0.ops _).top)
  | `The => `(description)
  | _ => Macro.throwErrorAt x "unbound name (use a binder or an ambient splice ‹q›)"

private def unsupported {α : Type} : MacroM α :=
  Macro.throwError "outside the single-sorted LK quotation fragment"

private def backend (asTerm : Bool) (k ctx : Lean.Term) : Backend Unit :=
  { FOL.Quotation.backend atom k ctx with
    bound := fun n _ => do
      let mut index ← `(Fin.mk 0 (Nat.zero_lt_succ _))
      for _ in [:n] do
        index ← `(Fin.succ $index)
      `(LK0.Expr.var $index)
    weaken := fun layer _ q =>
      match layer with
      | .object => `(LK0.Expr.shift $q)
      | .pure => unsupported
    neg := fun p => `(LK0.Expr.neg $p)
    ite := fun p x y => `(LK0.Expr.cond $p $x $y)
    binary := fun op x y =>
      match op with
      | .app =>
        if x.raw.isIdent && x.raw.getId.eraseMacroScopes == `description then `(description $y)
        else Macro.throwError "splice a first-order application as a native term or formula"
      | .equal => `(LK0.Expr.eq $x $y)
      | .conj => `(LK0.Expr.conj $x $y)
      | .disj => `(LK0.Expr.disj $x $y)
      | .imp => `(LK0.Expr.imp $x $y)
      | .iff => `((LK0.ops _).iff $x $y)
      | _ => unsupported
    bind := fun op _ p =>
      match op with
      | .all => `(LK0.Expr.all $p)
      | .ex => `(LK0.Expr.ex $p)
      | .lam => `(Predicate.mk $p)
      | _ => unsupported
    finish := fun _ layer p =>
      match layer with
      | .object =>
        if asTerm then `(($p : LK0.Term $k)) else `(($p : LK0.Formula $k))
      | .pure => unsupported }

scoped macro "isa_lk%[" k:term:max " | " p:isaExpr "]" : term => do
  Isabelle.Quotation.expand (backend false) (← `(isaInput| $k | $p))

scoped macro "isa_lk_term%[" k:term:max " | " p:isaExpr "]" : term => do
  Isabelle.Quotation.expand (backend true) (← `(isaInput| $k | $p))

syntax isaLKBlock := isaExpr

private def side (k : Lean.Term) (ps : TSyntaxArray ``isaLKBlock) : MacroM Lean.Term := do
  Sequents.Quotation.context (← `(LK0.Formula $k)) (fun raw => do
    let p : TSyntax `isaExpr := ⟨raw⟩
    `(isa_lk%[$k | $p])) ps.raw

/-- The comma-separated blocks include Isabelle sequence variables such as `$G`. -/
scoped macro "isa_lk_seq%[" k:term:max " | " h:isaLKBlock,* " ⊢ " e:isaLKBlock,* "]" : term => do
  `(FirstOrder.seq (k := $k) [] $(← side k h.getElems) $(← side k e.getElems))

end
end Silmaril.Logic.Isabelle.Logics.LK0.Quotation
