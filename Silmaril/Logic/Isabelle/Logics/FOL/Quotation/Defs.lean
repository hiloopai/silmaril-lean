module

public import Silmaril.Logic.Isabelle.Logics.FOL.Thms
public import Silmaril.Logic.Isabelle.Quotation.Defs

/-! # Structural first-order quotations using the shared Isabelle grammar -/

namespace Silmaril.Logic.Isabelle.Logics.FOL.Quotation

public meta section

open Lean Isabelle.Quotation

private def unsupported {α : Type} : MacroM α :=
  Macro.throwError "outside the single-sorted first-order quotation fragment"

def atom (x : Ident) : MacroM Lean.Term :=
  match x.getId.eraseMacroScopes with
  | `False => `(Formula.bot)
  | `True => `(Formula.imp Formula.bot Formula.bot)
  | _ => Macro.throwErrorAt x "unbound name (use a binder or an ambient splice ‹q›)"

/-- Bound names are resolved by the shared grammar. Lean checks the index
against the actual scope. A splice crosses each binder by shifting once. -/
def backend (name : Ident → MacroM Lean.Term) (k _ : Lean.Term) : Backend Unit where
  typeName x :=
    if x.getId.eraseMacroScopes == `i then do return ()
    else Macro.throwErrorAt x "expected the individual sort i"
  typeVar _ := unsupported
  typeSplice _ _ := unsupported
  arrow _ _ := unsupported
  atom := name
  bound n _ := `(Institution.Examples.UFOL.Term.var ⟨$(quote n), by omega⟩)
  free _ _ := unsupported
  param _ := unsupported
  weaken layer _ q :=
    match layer with
    | .object => `(($q).shift)
    | .pure => unsupported
  judge _ := unsupported
  neg p := `(Formula.neg $p)
  ite _ _ _ := unsupported
  binary op x y :=
    match op with
    | .app => `($x $y)
    | .equal => `(Formula.eq $x $y)
    | .conj => `(Formula.conj $x $y)
    | .disj => `(Formula.disj $x $y)
    | .imp => `(Formula.imp $x $y)
    | .iff => `(Formula.iff $x $y)
    | _ => unsupported
  bind op _ p :=
    match op with
    | .all => `(Formula.all $p)
    | .ex => `(Formula.ex $p)
    | _ => unsupported
  finish _ layer p :=
    match layer with
    | .object => `(($p : Formula $k))
    | .pure => unsupported

/-- A deeply embedded formula in an ambient scope of k variables. -/
scoped macro "isa_fol%[" k:term:max " | " p:isaExpr "]" : term => do
  Isabelle.Quotation.expand (backend atom) (← `(isaInput| $k | $p))

end
end Silmaril.Logic.Isabelle.Logics.FOL.Quotation
