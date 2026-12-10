module

public import Silmaril.Logic.Isabelle.Logics.LCF.Language.Thms
public import Silmaril.Logic.Isabelle.Quotation.Defs

/-! # LCF term and formula backends for the Isabelle inner syntax -/

namespace Silmaril.Logic.Isabelle.Logics.LCF.Quotation

public meta section

open Lean Isabelle.Quotation

/-- Saturated primitive applications expand directly to sorted constructors. -/
private def applyTerm (f t : Lean.Term) : MacroM Lean.Term := do
  match f with
  | `(Tm.fix) | `(Tm.inl) | `(Tm.inr) | `(Tm.fst) | `(Tm.snd) | `(Tm.pair)
  | `(Tm.when) | `(Form.less) => `($f $t)
  | `(Tm.pair $x) => `(Tm.pair $x $t)
  | `(Tm.when $x) => `(Tm.when $x $t)
  | `(Tm.when $x $y) => `(Tm.when $x $y $t)
  | `(Form.less $x) => `(Form.less $x $t)
  | _ => `(Tm.app $f $t)

def backend (formula : Bool) (g _ : Lean.Term) : Backend Lean.Term where
  typeName x :=
    match x.getId.eraseMacroScopes with
    | `tr => `(Ty.tr)
    | `void => `(Ty.void)
    | _ => Macro.throwErrorAt x "expected tr, void or a type parameter #n"
  typeVar n := `(Ty.param $(Lean.quote n))
  typeSplice _ _ := Macro.throwError "use an LCF type parameter"
  arrow a b := `(Ty.arr $a $b)
  atom x :=
    match x.getId.eraseMacroScopes with
    | `UU => `(Tm.uu)
    | `TT => `(Tm.bit true)
    | `FF => `(Tm.bit false)
    | `VOID => `(Tm.void)
    | `FIX => `(Tm.fix)
    | `PAIR => `(Tm.pair)
    | `INL => `(Tm.inl)
    | `INR => `(Tm.inr)
    | `FST => `(Tm.fst)
    | `SND => `(Tm.snd)
    | `WHEN => `(Tm.when)
    | `less => `(Form.less)
    | _ => Macro.throwErrorAt x "unknown LCF name"
  bound i a := do
    let mut t ← `(Tm.arg (a := $a))
    for _ in [:i] do t ← `(Tm.up $t)
    return t
  free n a := `(Tm.par (a := $a) $n)
  param _ := Macro.throwError "expected an LCF object"
  weaken _ a t := `(Tm.up (b := $a) $t)
  judge _ := Macro.throwError "use LCF.judgment on the object formula"
  neg p := `(Form.neg $p)
  ite p x y := `(Tm.cond $p $x $y)
  binary op x y :=
    match op with
    | .app => applyTerm x y
    | .equal => `(Form.eq $x $y)
    | .conj => `(Form.conj $x $y)
    | .disj => `(Form.disj $x $y)
    | .imp => `(Form.imp $x $y)
    | .iff => `(Form.iff $x $y)
    | _ => Macro.throwError "expected an LCF object connective"
  bind op a t :=
    match op with
    | .lam => `(Tm.lam (a := $a) $t)
    | .all => `(Form.all (a := $a) $t)
    | .ex => `(Form.ex (a := $a) $t)
    | .metaAll => Macro.throwError "expected an LCF object binder"
  finish _ layer t := do
    if let .pure := layer then Macro.throwError "expected an LCF object"
    if formula then `(($t : Form $g)) else `(($t : Tm $g _))

private def expand (formula : Bool) (input : TSyntax ``isaInput) : MacroM Lean.Term := do
  let `(isaInput| $_:term $[; $_:isaFree,*]? | $_) := input
    | Macro.throwError "LCF takes one environment type"
  Isabelle.Quotation.expand (backend formula) input

/-- The input slot is the LCF environment type. The optional free names denote parameters. -/
scoped macro "lcf%[" input:isaInput "]" : term => expand true input

scoped macro "lcf_term%[" input:isaInput "]" : term => expand false input

end
end Silmaril.Logic.Isabelle.Logics.LCF.Quotation
