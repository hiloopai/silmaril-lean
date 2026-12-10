module

public import Silmaril.Logic.Isabelle.Logics.CCL.Observation.Thms
public import Silmaril.Logic.Isabelle.Quotation.Defs

/-! # Closed CCL program quotations using the Isabelle inner syntax -/

namespace Silmaril.Logic.Isabelle.Logics.CCL.Quotation

@[expose] public section

def fst (p : Body) : Body := .cases p .bot .bot .x .bot (.bit true)
def snd (p : Body) : Body := .cases p .bot .bot .y .bot (.bit true)

def fix (f : Body) : Body :=
  let d := Body.lam (.app .env (.app .x .x)) f
  .app d d

/-- The current argument is x. Outer arguments are captured newest first. -/
def bound : ℕ → Body
  | 0 => .x
  | i + 1 => fst (snd^[i] .env)

end

public meta section
open Lean Isabelle.Quotation

private def applyTerm (f t : Lean.Term) : MacroM Lean.Term := do
  match f with
  | `(Body.pair) | `(fst) | `(snd) | `(fix) => `($f $t)
  | `(Body.pair $x) => `(Body.pair $x $t)
  | _ => `(Body.app $f $t)

def backend (_ _ : Lean.Term) : Backend Unit where
  typeName x := if x.getId.eraseMacroScopes == `i then pure () else Macro.throwErrorAt x "expected i"
  typeVar _ := Macro.throwError "expected i"
  typeSplice _ _ := Macro.throwError "expected i"
  arrow _ _ := Macro.throwError "CCL programs have sort i"
  atom x :=
    match x.getId.eraseMacroScopes with
    | `true => `(Body.bit true)
    | `false => `(Body.bit false)
    | `bot => `(Body.bot)
    | `pair => `(Body.pair)
    | `fst => `(fst)
    | `snd => `(snd)
    | `fix => `(fix)
    | _ => Macro.throwErrorAt x "unknown CCL name"
  bound i _ := `(bound $(Lean.quote i))
  free _ _ := Macro.throwError "use a closed splice"
  param _ := Macro.throwError "expected a CCL program"
  weaken _ _ t := `(Body.subst $t (.bit true) (.bit true) (.bit true))
  judge _ := Macro.throwError "use CCL.evaluation, equal or po on the programs"
  neg _ := Macro.throwError "expected a CCL program"
  ite p x y := `(Body.cases $p $x $y .bot .bot (.bit true))
  binary op x y :=
    match op with
    | .app => applyTerm x y
    | _ => Macro.throwError "expected a CCL program"
  bind op _ t :=
    match op with
    | .lam => `(Body.lam $t (.pair .x .env))
    | _ => Macro.throwError "expected a CCL lambda"
  finish _ layer t :=
    match layer with
    | .object => `(Body.call $t .tt .tt)
    | .pure => Macro.throwError "expected a CCL program"

/-- Splice a closed program as `‹t.embed›`. -/
scoped macro "ccl%[" t:isaExpr "]" : term => do
  Isabelle.Quotation.expand backend (← `(isaInput| () | $t))

end
end Silmaril.Logic.Isabelle.Logics.CCL.Quotation
