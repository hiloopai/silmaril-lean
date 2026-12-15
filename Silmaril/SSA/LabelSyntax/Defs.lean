module

public import Silmaril.SSA.Krishnaswami.Lab.Syntax.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Syntax.Thms
public meta import Lean.Elab.Term

/-!
# Named terms for Neel Krishnaswami's λ_iter, λ_lab and EEC†

This is new Silmaril syntax for the intrinsically typed families in *ssa-v2*,
revision 80df7eaef18731316a51ccf036a32b6eb662b033. See
`docs/projects/compilers/ssa-label-syntax.md` for the grammar and source sections.
-/

public meta section

namespace Silmaril.SSA.LabelSyntax

open Lean

declare_syntax_cat labelExpr (behavior := both)
syntax ident : labelExpr
syntax "(" labelExpr ")" : labelExpr
syntax "(" labelExpr " : " term ")" : labelExpr
syntax &"embed" "(" term ")" : labelExpr
syntax "(" ")" : labelExpr
syntax "(" labelExpr "," labelExpr ")" : labelExpr
syntax &"pop" "(" term "," labelExpr ")" : labelExpr
syntax &"eop" "(" term "," labelExpr ")" : labelExpr
syntax &"inl" "(" labelExpr ")" : labelExpr
syntax &"inr" "(" labelExpr ")" : labelExpr
syntax &"abort" "(" labelExpr ")" : labelExpr
syntax "let " ident " := " labelExpr "; " labelExpr : labelExpr
syntax "let " "(" ident "," ident ")" " := " labelExpr "; " labelExpr : labelExpr
syntax &"case" labelExpr &"of" "|" ident " => " labelExpr "|" ident " => " labelExpr : labelExpr
syntax &"loop" ident " := " labelExpr "; " labelExpr : labelExpr
syntax &"up" "(" labelExpr ")" : labelExpr

syntax "fun " ident " => " labelExpr : labelExpr
syntax &"call" "(" labelExpr "," labelExpr ")" : labelExpr
syntax &"fst" "(" labelExpr ")" : labelExpr
syntax &"snd" "(" labelExpr ")" : labelExpr
syntax &"top" "(" ")" : labelExpr
syntax &"slet" ident " := " labelExpr "; " labelExpr : labelExpr
syntax &"fix" ident " := " labelExpr "; " labelExpr : labelExpr

syntax &"lin" ident " => " labelExpr : labelExpr
syntax &"lapp" "(" labelExpr "," labelExpr ")" : labelExpr
syntax &"thunk" "(" labelExpr ")" : labelExpr
syntax &"force" "(" labelExpr ")" : labelExpr
syntax "let " "(" ")" " := " labelExpr "; " labelExpr : labelExpr
syntax &"tens" "(" labelExpr "," labelExpr ")" : labelExpr
syntax "let " "⟨" ident "," ident "⟩" " := " labelExpr "; " labelExpr : labelExpr
syntax "match " labelExpr " with " "|" ident " => " labelExpr "|" ident " => " labelExpr : labelExpr
syntax &"absurd" "(" labelExpr ")" : labelExpr
syntax &"opl" "(" term "," labelExpr "," labelExpr ")" : labelExpr
syntax &"loop" "[" term "," term "]" ident " := " labelExpr "; " labelExpr : labelExpr
syntax &"fix" "[" term "," term "]" ident " := " labelExpr "; " labelExpr : labelExpr

/-- The parsed body of a named quotation. -/
abbrev Body := TSyntax `labelExpr

/-- Ignore grouping when recognizing an instruction on the right of a binding. -/
partial def ungroup (t : Body) : Body :=
  match t with
  | `(labelExpr| ($a)) => ungroup a
  | _ => t

/-- Names in context order, with macro scopes intact. -/
structure Scope where
  values : List Name := []
  labels : List Name := []

/-- Simultaneous declarations must be distinct. Nested declarations may shadow. -/
def names (ids : Array Ident) : MacroM (List Name) := do
  let mut result := []
  for id in ids do
    if result.contains id.getId then
      Macro.throwErrorAt id s!"duplicate binder '{id.getId}'"
    result := id.getId :: result
  return result.reverse

/-- The new variable has index zero. -/
def Scope.bind (s : Scope) (x : Ident) : Scope := { s with values := x.getId :: s.values }

/-- A product elimination binds the right component at index zero. -/
def Scope.bindPair (s : Scope) (x y : Ident) : MacroM Scope := do
  if x.getId == y.getId then Macro.throwErrorAt y s!"duplicate binder '{y.getId}'"
  return (s.bind x).bind y

/-- A stoup binder replaces the previous stoup. -/
def Scope.stoup (s : Scope) (x : Ident) : Scope := { s with labels := [x.getId] }

/-- Resolve an object variable to an intrinsically typed index, without Lean name resolution. -/
def index (xs : List Name) (x : Ident) (kind : String) (eec := false) : MacroM Term :=
  withRef x do
    let some n := xs.idxOf? x.getId
      | Macro.throwErrorAt x s!"unknown {kind} '{x.getId}'"
    let mut v ← if eec then `(SSA.EEC.Var.z) else `(SSA.Var.z)
    for _ in [:n] do
      v ← if eec then `(SSA.EEC.Var.s $v) else `(SSA.Var.s $v)
    return v

/-- Force even unused names to stand for real slots, allowing an unnamed context tail. -/
def contextPrefix (n : Nat) : MacroM Term := do
  let mut ctx ← `(_)
  for _ in [:n] do ctx ← `(List.cons _ $ctx)
  return ctx

/-- The intrinsic judgement of a quotation. -/
inductive Judgment
  | iter | lab | val | cmp
  deriving BEq

private def Judgment.family : Judgment → Name
  | .iter => ``SSA.Tm
  | .lab => ``SSA.LTm
  | .val => ``SSA.EEC.Val
  | .cmp => ``SSA.EEC.Cmp

private def Judgment.data : Judgment → Judgment
  | .iter | .lab => .iter
  | .val | .cmp => .val

/-- Build a reference to a specific constructor, immune to shadowing at the use site. -/
def construct (family : Name) (ctor : String) (args : Array Term) : MacroM Term := do
  let f := mkCIdentFrom (← getRef) (.str family ctor)
  `($f:ident $args*)

private def Judgment.type (j : Judgment) (ctx st result : Term) : MacroM Term :=
  match j with
  | .iter => `(SSA.Tm _ _ $ctx $result)
  | .lab => `(SSA.LTm _ $ctx $st $result)
  | .val => `(SSA.EEC.Val _ $ctx $result)
  | .cmp => `(SSA.EEC.Cmp _ $ctx $st $result)

/-- Expand a body in an existing scope. The constructor types check all implicit indices. -/
partial def expandBody (j : Judgment) (s : Scope) (t : Body) : MacroM Term :=
  withRef t <| Macro.withIncRecDepth t do
    let same := expandBody j s
    let data := expandBody j.data s
    let body := expandBody j
    let mk := construct j.family
    let invalid : MacroM Term := Macro.throwErrorAt t s!"unsupported syntax for {j.family}"
    let only (js : List Judgment) (r : MacroM Term) := if js.contains j then r else invalid
    match t with
    | `(labelExpr| ($a)) => same a
    | `(labelExpr| ($a : $ty)) =>
      let ty ← j.type (← `(_)) (← `(_)) ty
      `(($(← same a) : $ty))
    | `(labelExpr| embed($a)) => return a
    | `(labelExpr| $x:ident) =>
      if j == .iter || j == .val then
        mk "var" #[← index s.values x "variable" (j == .val)]
      else if s.labels == [x.getId] then
        mk "stoup" #[]
      else
        Macro.throwErrorAt x s!"unknown stoup '{x.getId}'"
    | `(labelExpr| ()) =>
      match j with
      | .iter | .val => mk "unit" #[]
      | .cmp => `(SSA.EEC.Cmp.star)
      | .lab => invalid
    | `(labelExpr| ($a, $b)) => mk "pair" #[← same a, ← same b]
    | `(labelExpr| let $x := $a; $b) =>
      let cont ← body (s.bind x) b
      if j == .lab then
        if let `(labelExpr| eop($f, $v)) := ungroup a then
          return ← `(SSA.LTm.op $f $(← data v) $cont)
      mk "let_" #[← data a, cont]
    | `(labelExpr| let ($x, $y) := $a; $b) =>
      mk "letpair" #[← data a, ← body (← s.bindPair x y) b]
    | `(labelExpr| case $a of | $x => $b | $y => $c) =>
      mk "case" #[← data a, ← body (s.bind x) b, ← body (s.bind y) c]
    | `(labelExpr| abort($a)) => mk "abort" #[← data a]
    | `(labelExpr| pop($p, $a)) => only [.iter, .val] do
      mk "pop" #[p, ← same a]
    | `(labelExpr| eop($f, $a)) =>
      match j with
      | .iter => `(SSA.Tm.eop $f $(← same a))
      | .cmp => `(SSA.EEC.Cmp.opd $f $(← data a))
      | _ => invalid
    | `(labelExpr| loop $x := $a; $b) => only [.iter] do
      `(SSA.Tm.iter $(← same a) $(← body (s.bind x) b))
    | `(labelExpr| up($a)) => only [.iter] do
      `(SSA.Tm.up $(← same a))
    | `(labelExpr| inl($a)) => only [.iter, .val, .cmp] do
      mk "inl" #[← same a]
    | `(labelExpr| inr($a)) => only [.iter, .val, .cmp] do
      mk "inr" #[← same a]
    | `(labelExpr| top()) => only [.lab, .cmp] do
      mk "top" #[]
    | `(labelExpr| fst($a)) => only [.lab, .cmp] do
      mk "fst" #[← same a]
    | `(labelExpr| snd($a)) => only [.lab, .cmp] do
      mk "snd" #[← same a]
    | `(labelExpr| fun $x => $b) => only [.lab, .cmp] do
      mk "lam" #[← body (s.bind x) b]
    | `(labelExpr| call($k, $v)) => only [.lab, .cmp] do
      mk "app" #[← same k, ← data v]
    | `(labelExpr| slet $k := $a; $b) => only [.lab, .cmp] do
      mk "slet" #[← same a, ← body (s.stoup k) b]
    | `(labelExpr| fix $k := $a; $b) => only [.lab] do
      `(SSA.LTm.fix $(← same a) $(← body (s.stoup k) b))
    | `(labelExpr| lin $z => $b) => only [.val] do
      `(SSA.EEC.Val.llam $(← expandBody .cmp (s.stoup z) b))
    | `(labelExpr| thunk($a)) => only [.val] do
      `(SSA.EEC.Val.thunk $(← expandBody .cmp { s with labels := [] } a))
    | `(labelExpr| force($v)) => only [.cmp] do
      `(SSA.EEC.Cmp.force $(← data v))
    | `(labelExpr| lapp($v, $a)) => only [.cmp] do
      `(SSA.EEC.Cmp.lapp $(← data v) $(← same a))
    | `(labelExpr| let () := $a; $b) => only [.cmp] do
      `(SSA.EEC.Cmp.letstar $(← same a) $(← body { s with labels := [] } b))
    | `(labelExpr| tens($v, $a)) => only [.cmp] do
      `(SSA.EEC.Cmp.tens $(← data v) $(← same a))
    | `(labelExpr| let ⟨$x, $z⟩ := $a; $b) => only [.cmp] do
      `(SSA.EEC.Cmp.lettens $(← same a) $(← body ((s.bind x).stoup z) b))
    | `(labelExpr| match $a with | $x => $b | $y => $c) => only [.cmp] do
      mk "match_" #[← same a, ← body (s.stoup x) b, ← body (s.stoup y) c]
    | `(labelExpr| absurd($a)) => only [.cmp] do
      `(SSA.EEC.Cmp.absurd $(← same a))
    | `(labelExpr| opl($f, $a, $k)) => only [.cmp] do
      `(SSA.EEC.Cmp.opl $f $(← data a) $(← same k))
    | `(labelExpr| loop [$A, $B] $z := $a; $b) => only [.cmp] do
      `(SSA.EEC.Cmp.iter (S₁ := $A) (S₂ := $B) $(← same a) $(← body (s.stoup z) b))
    | `(labelExpr| fix [$L, $M] $k := $a; $b) => only [.cmp] do
      `(SSA.EEC.Cmp.fix (L := $L) (M := $M) $(← same a) $(← body (s.stoup k) b))
    | _ => invalid

/-- Translate a quotation to Lean constructor syntax, checking its context prefixes. -/
def expand (j : Judgment) (xs ks : Array Ident) (t : Body) : MacroM Term := do
  let s := { values := ← names xs, labels := ← names ks : Scope }
  let st ← match j, ks.size with
    | .iter, 0 | .val, 0 | .lab, 1 => `(_)
    | .cmp, 0 => `(none)
    | .cmp, 1 => `(some _)
    | _, _ => Macro.throwErrorAt t s!"wrong number of stoup names for {j.family}"
  let ty ← j.type (← contextPrefix xs.size) st (← `(_))
  `(($(← expandBody j s t) : $ty))

/-- Elaborate a quotation against an expected intrinsic type in the caller's Lean context. -/
def elaborate (j : Judgment) (xs ks : Array Ident) (t : Body) (expected : Expr) :
    Elab.Term.TermElabM Expr := do
  let stx ← Elab.liftMacroM (expand j xs ks t)
  Elab.Term.withoutErrToSorry <| Elab.Term.elabTermEnsuringType stx expected

/-- A λ_iter term. Effect, signature and result come from its expected type. -/
scoped macro "iter%" "[" xs:ident,* "]" "{" t:labelExpr "}" : term =>
  expand .iter xs.getElems #[] t

/-- A λ_lab label or region with a single named stoup. -/
scoped macro "lab%" "[" xs:ident,* "]" "[" k:ident "]" "{" t:labelExpr "}" : term =>
  expand .lab xs.getElems #[k] t

/-- An EEC† value. -/
scoped macro "eecVal%" "[" xs:ident,* "]" "{" t:labelExpr "}" : term =>
  expand .val xs.getElems #[] t

/-- An EEC† computation with empty or singleton stoup. -/
scoped macro "eec%" "[" xs:ident,* "]" "[" ks:ident,* "]" "{" t:labelExpr "}" : term =>
  expand .cmp xs.getElems ks.getElems t

end Silmaril.SSA.LabelSyntax
