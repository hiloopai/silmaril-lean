module

public import Silmaril.SSA.LabelSyntax.Defs
public import Silmaril.SSA.Krishnaswami.Lex.Lets.Thms
public import Silmaril.SSA.Krishnaswami.Lex.Back.Thms

/-!
# Named lexical SSA regions

New notation for Neel Krishnaswami's *ssa-v2*, `notes/ssa.md` §§1–2.
A where-block introduces all its labels at once. Its parameters are local
to their respective bodies. See `docs/projects/compilers/ssa-label-syntax.md`.
-/

public meta section

namespace Silmaril.SSA.LabelSyntax

open Lean

declare_syntax_cat labelDecl
syntax ident "(" ident " : " term ")" " => " labelExpr : labelDecl
syntax "where " "{" labelExpr "}" "[" labelDecl,* "]" : labelExpr
syntax &"br" ident "(" labelExpr ")" : labelExpr
syntax "let " ident " ← " labelExpr "; " labelExpr : labelExpr
syntax "let " "(" ident "," ident ")" " ← " labelExpr "; " labelExpr : labelExpr
syntax &"case!" labelExpr &"of" "|" ident " => " labelExpr "|" ident " => " labelExpr : labelExpr

private structure Row where
  label : Ident
  param : Ident
  ty : Term
  body : Body

private def readRow (d : TSyntax `labelDecl) : MacroM Row :=
  match d with
  | `(labelDecl| $k:ident($x : $A) => $t) => return ⟨k, x, A, t⟩
  | _ => Macro.throwErrorAt d "expected a label, typed parameter and body"

/-- Build a dependent block table in declaration order for lexical, ANF or strict regions. -/
def expandWhere (s : Scope) (t : Body) (decls : Array (TSyntax `labelDecl))
    (entry block : Scope → Body → MacroM Term) (wh cons : Name) : MacroM Term := do
  let rows ← decls.mapM readRow
  let locals ← names (rows.map (·.label))
  let s := { s with labels := locals ++ s.labels }
  let types := rows.map (·.ty)
  let main ← entry s t
  let mut table ← `(fun _ x => nomatch x)
  for r in rows.reverse do
    let b ← block (s.bind r.param) r.body
    let c := mkCIdentFrom r.label cons
    table ← `($c:ident $b $table)
  let f := mkCIdentFrom (← getRef) wh
  `($f:ident [$types,*] $main $table)

namespace Lexical

/-- Expand to a region. Ordinary bindings and cases use pure λ_iter expressions. -/
partial def expandBody (s : Scope) (t : Body) : MacroM Term :=
  withRef t <| Macro.withIncRecDepth t do
    let expr := LabelSyntax.expandBody .iter s
    match t with
    | `(labelExpr| ($r)) => expandBody s r
    | `(labelExpr| embed($r)) => return r
    | `(labelExpr| br $k($a)) => `(SSA.Rgn.br $(← index s.labels k "label") $(← expr a))
    | `(labelExpr| abort($a)) => `(SSA.Rgn.abort $(← expr a))
    | `(labelExpr| let $x := $a; $b) =>
      `(SSA.Rgn.let_ (ε := .pure) $(← expr a) $(← expandBody (s.bind x) b))
    | `(labelExpr| let $x ← $a; $b) =>
      `(SSA.Rgn.let_ (ε := .imp) $(← expr a) $(← expandBody (s.bind x) b))
    | `(labelExpr| let ($x, $y) := $a; $b) =>
      `(SSA.Rgn.letpair (ε := .pure) $(← expr a) $(← expandBody (← s.bindPair x y) b))
    | `(labelExpr| let ($x, $y) ← $a; $b) =>
      `(SSA.Rgn.letpair (ε := .imp) $(← expr a) $(← expandBody (← s.bindPair x y) b))
    | `(labelExpr| case $a of | $x => $b | $y => $c) =>
      `(SSA.Rgn.case (ε := .pure) $(← expr a) $(← expandBody (s.bind x) b) $(← expandBody (s.bind y) c))
    | `(labelExpr| case! $a of | $x => $b | $y => $c) =>
      `(SSA.Rgn.case (ε := .imp) $(← expr a) $(← expandBody (s.bind x) b) $(← expandBody (s.bind y) c))
    | `(labelExpr| where { $r } [$ds,*]) =>
      expandWhere s r ds.getElems expandBody expandBody ``SSA.Rgn.wh ``SSA.Rgn.consBlocks
    | _ => Macro.throwErrorAt t "expected a lexical SSA region"

/-- Check the named prefixes of both contexts against the intrinsic region type. -/
def expand (xs ks : Array Ident) (t : Body) : MacroM Term := do
  let s := { values := ← names xs, labels := ← names ks : Scope }
  let ty ← `(SSA.Rgn _ $(← contextPrefix xs.size) $(← contextPrefix ks.size))
  `(($(← expandBody s t) : $ty))

/-- Elaborate a lexical region against the expected Lean type. -/
def elaborate (xs ks : Array Ident) (t : Body) (expected : Expr) : Elab.Term.TermElabM Expr := do
  let stx ← Elab.liftMacroM (expand xs ks t)
  Elab.Term.withoutErrToSorry <| Elab.Term.elabTermEnsuringType stx expected

end Lexical

/-- Quote a lexical region, naming the value context and then the exit context. -/
scoped macro "lexSSA%" "[" xs:ident,* "]" "[" ks:ident,* "]" "{" t:labelExpr "}" : term =>
  Lexical.expand xs.getElems ks.getElems t

end Silmaril.SSA.LabelSyntax
