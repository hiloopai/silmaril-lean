module

public import Silmaril.SSA.LabelSyntax.Lexical.Defs
public import Silmaril.SSA.Krishnaswami.Ord.Erase.Thms

/-!
# Ordinary SSA and strict regions

New named syntax for Neel Krishnaswami's *ssa-v2*, `notes/ssa.md` §§3–4.
Program construction uses his erasure of strict regions to well-formed programs.
-/

public meta section

namespace Silmaril.SSA.LabelSyntax

open Lean

namespace Ordinary

/-- Typed targets in `SSA.Ord`. Program input uses the grammar of strict regions. -/
inductive Form
  | value | terminator | block | anf | strict | program
  deriving BEq

private def Form.family : Form → Name
  | .value => ``SSA.Ord.Val
  | .terminator => ``SSA.Ord.Tmr
  | .block => ``SSA.Ord.Blk
  | .anf => ``SSA.Ord.ARgn
  | .strict => ``SSA.Ord.SRgn
  | .program => ``SSA.Ord.WfProg

private partial def value (s : Scope) (t : Body) : MacroM Term :=
  withRef t <| Macro.withIncRecDepth t do
    match t with
    | `(labelExpr| ($a)) => value s a
    | `(labelExpr| ($a : $ty)) => `(($(← value s a) : SSA.Ord.Val _ _ $ty))
    | `(labelExpr| embed($a)) => return a
    | `(labelExpr| $x:ident) => `(SSA.Ord.Val.var $(← index s.values x "variable"))
    | `(labelExpr| ()) => `(SSA.Ord.Val.unit)
    | `(labelExpr| ($a, $b)) => `(SSA.Ord.Val.pair $(← value s a) $(← value s b))
    | `(labelExpr| inl($a)) => `(SSA.Ord.Val.inl $(← value s a))
    | `(labelExpr| inr($a)) => `(SSA.Ord.Val.inr $(← value s a))
    | _ => Macro.throwErrorAt t "expected an ordinary SSA value"

private partial def terminator (s : Scope) (t : Body) : MacroM Term :=
  withRef t <| Macro.withIncRecDepth t do
    match t with
    | `(labelExpr| ($a)) => terminator s a
    | `(labelExpr| embed($a)) => return a
    | `(labelExpr| br $k($v)) => `(SSA.Ord.Tmr.br $(← index s.labels k "label") $(← value s v))
    | `(labelExpr| case $v of | $x => $b | $y => $c) =>
      `(SSA.Ord.Tmr.case $(← value s v) $(← terminator (s.bind x) b) $(← terminator (s.bind y) c))
    | `(labelExpr| abort($v)) => `(SSA.Ord.Tmr.abort $(← value s v))
    | _ => Macro.throwErrorAt t "expected an ordinary SSA terminator"

/-- Blocks, ANF regions and strict regions share the atomic binding rules. -/
private partial def bindings (form : Form) (s : Scope) (t : Body) : MacroM Term :=
  withRef t <| Macro.withIncRecDepth t do
    let next := bindings form
    let mk := construct form.family
    match t with
    | `(labelExpr| ($a)) => next s a
    | `(labelExpr| embed($a)) => return a
    | `(labelExpr| let ($x, $y) := $v; $b) =>
      mk "letpair" #[← value s v, ← next (← s.bindPair x y) b]
    | `(labelExpr| let $x := $v; $b) =>
      let body ← next (s.bind x) b
      match ungroup v with
      | `(labelExpr| pop($p, $a)) => mk "pop" #[p, ← value s a, body]
      | `(labelExpr| eop($f, $a)) => mk "eop" #[f, ← value s a, body]
      | `(labelExpr| abort($a)) =>
        unless form == .anf do Macro.throwErrorAt v "only ANF has an abort binding"
        `(SSA.Ord.ARgn.abort $(← value s a) $body)
      | _ => mk "let_" #[← value s v, body]
    | `(labelExpr| where { $entry } [$ds,*]) =>
      match form with
      | .anf =>
        expandWhere s entry ds.getElems next next ``SSA.Ord.ARgn.wh ``SSA.Ord.consName
      | .strict =>
        expandWhere s entry ds.getElems terminator next ``SSA.Ord.SRgn.tmr ``SSA.Ord.consName
      | _ => Macro.throwErrorAt t "a flat block cannot declare labels"
    | _ =>
      match form with
      | .block => `(SSA.Ord.Blk.end_ $(← terminator s t))
      | .strict => `(SSA.Ord.SRgn.tmr [] $(← terminator s t) (fun _ x => nomatch x))
      | .anf =>
        match t with
        | `(labelExpr| br $k($v)) => mk "br" #[← index s.labels k "label", ← value s v]
        | `(labelExpr| case $v of | $x => $b | $y => $c) =>
          mk "case" #[← value s v, ← next (s.bind x) b, ← next (s.bind y) c]
        | _ => Macro.throwErrorAt t "expected an ANF region"
      | _ => Macro.throwUnsupported

/-- Expand an ordinary SSA quotation. Check even unused names against the context prefixes. -/
def expand (form : Form) (xs ks : Array Ident) (t : Body) : MacroM Term := do
  let s := { values := ← names xs, labels := ← names ks : Scope }
  let ctx ← contextPrefix xs.size
  let labs ← contextPrefix ks.size
  let f := mkCIdentFrom t form.family
  match form with
  | .value =>
    unless ks.isEmpty do Macro.throwErrorAt t "an ordinary SSA value has no label context"
    `(($(← value s t) : SSA.Ord.Val _ $ctx _))
  | .terminator => `(($(← terminator s t) : SSA.Ord.Tmr _ $ctx $labs))
  | .block => `(($(← bindings form s t) : SSA.Ord.Blk _ $ctx _ $labs))
  | .anf | .strict => `(($(← bindings form s t) : $f:ident _ $ctx $labs))
  | .program => `(SSA.Ord.SRgn.erase ($(← bindings .strict s t) : SSA.Ord.SRgn _ $ctx $labs))

/-- Elaborate an ordinary SSA quotation against the expected Lean type. -/
def elaborate (form : Form) (xs ks : Array Ident) (t : Body) (expected : Expr) :
    Elab.Term.TermElabM Expr := do
  let stx ← Elab.liftMacroM (expand form xs ks t)
  Elab.Term.withoutErrToSorry <| Elab.Term.elabTermEnsuringType stx expected

end Ordinary

/-- An ordinary SSA value. -/
scoped macro "ssaVal%" "[" xs:ident,* "]" "{" t:labelExpr "}" : term =>
  Ordinary.expand .value xs.getElems #[] t

/-- A terminator, including branch-local cases. -/
scoped macro "ssaTerm%" "[" xs:ident,* "]" "[" ks:ident,* "]" "{" t:labelExpr "}" : term =>
  Ordinary.expand .terminator xs.getElems ks.getElems t

/-- A flat block. Its binding telescope is inferred in declaration order. -/
scoped macro "ssaBlock%" "[" xs:ident,* "]" "[" ks:ident,* "]" "{" t:labelExpr "}" : term =>
  Ordinary.expand .block xs.getElems ks.getElems t

/-- An ANF region with atomic bindings and arbitrary regions in the case arms. -/
scoped macro "anfSSA%" "[" xs:ident,* "]" "[" ks:ident,* "]" "{" t:labelExpr "}" : term =>
  Ordinary.expand .anf xs.getElems ks.getElems t

/-- A strict region. The entry of a where-block must be a terminator. -/
scoped macro "strictSSA%" "[" xs:ident,* "]" "[" ks:ident,* "]" "{" t:labelExpr "}" : term =>
  Ordinary.expand .strict xs.getElems ks.getElems t

/-- A well-formed ordinary SSA program obtained by noncomputable strict-region erasure. -/
scoped macro "wfSSA%" "[" xs:ident,* "]" "[" ks:ident,* "]" "{" t:labelExpr "}" : term =>
  Ordinary.expand .program xs.getElems ks.getElems t

end Silmaril.SSA.LabelSyntax
