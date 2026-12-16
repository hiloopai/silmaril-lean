module

public import Silmaril.SSA.BlockSyntax.Backend
public meta import Lean.Elab.Term

/-!
# Typed block quotations

Original Silmaril notation inspired by VeIR's MLIR parser.
See `docs/ssa/guides/ssa-block-syntax.md` for references and checked examples.
-/

public meta section

namespace Silmaril.SSA.BlockSyntax

open Lean

declare_syntax_cat ssaName
declare_syntax_cat ssaParam
declare_syntax_cat ssaOp (behavior := both)
declare_syntax_cat ssaRegion (behavior := both)
declare_syntax_cat ssaBlock
declare_syntax_cat ssaBody (behavior := both)

syntax "%" ident : ssaName
syntax ssaName ":" term : ssaParam
syntax ident "(" ssaName,* ")" ssaRegion* : ssaOp
syntax "(" term ")" "(" ssaName,* ")" ssaRegion* : ssaOp
syntax &"region" "{" ssaBlock "}" : ssaRegion
syntax &"isolated" "{" ssaBlock "}" : ssaRegion
syntax "^" ident "(" ssaParam,* ")" ":" term "=>" ssaBody : ssaBlock
syntax &"yield" ssaName : ssaBody
syntax &"finish" ssaOp : ssaBody
syntax ssaName "=" ssaOp ":" term ";" ssaBody : ssaBody
syntax "(" ssaParam,* ")" "=" ssaOp ";" ssaBody : ssaBody

private structure Binding where
  id : Ident
  ty : Term

private abbrev Scope := List Binding

private def name (s : TSyntax `ssaName) : MacroM Ident :=
  match s with
  | `(ssaName| %$x:ident) => return x
  | _ => Macro.throwErrorAt s "expected an SSA value name"

private def parameter (p : TSyntax `ssaParam) : MacroM Binding := do
  match p with
  | `(ssaParam| $v:ssaName : $ty) => return ⟨← name v, ty⟩
  | _ => Macro.throwErrorAt p "expected a typed SSA parameter"

private def context (xs : Scope) : MacroM Term := do
  let types := (xs.map (·.ty)).toArray
  `([$types,*])

/-- Names retain Lean macro scopes. Do not allow a second definition
of any visible name, even if the first definition is unused. -/
private def extend (scope localNames : Scope) : MacroM Scope := do
  let mut seen := scope.map (·.id.getId)
  for v in localNames do
    if seen.contains v.id.getId then
      Macro.throwErrorAt v.id s!"duplicate SSA value '%{v.id.getId}'"
    seen := v.id.getId :: seen
  return localNames ++ scope

private def reference (b : Term) (xs : Scope) (v : TSyntax `ssaName) : MacroM Term := withRef v do
  let id ← name v
  let mut ref ← `(Backend.first $b)
  for binding in xs do
    if binding.id.getId == id.getId then
      let A := binding.ty
      return ← `(($ref : Backend.Ref $b $(← context xs) $A))
    ref ← `(Backend.older $b $ref)
  Macro.throwErrorAt v s!"unknown SSA value '%{id.getId}'"

mutual

private partial def block (b : Term) (outer : Scope) (stx : TSyntax `ssaBlock) : MacroM Term :=
  withRef stx <| Macro.withIncRecDepth stx do
    match stx with
    | `(ssaBlock| ^$_:ident ($ps:ssaParam,*) : $R => $body:ssaBody) =>
      let xs ← extend outer (← ps.getElems.toList.mapM parameter)
      let code ← statements b xs R body
      `(($code : Backend.Code $b $(← context xs) $R))
    | _ => Macro.throwErrorAt stx "expected a typed block"

private partial def operation (b : Term) (xs : Scope) (stx : TSyntax `ssaOp) : MacroM Term :=
  withRef stx <| Macro.withIncRecDepth stx do
    let apply := fun (head : Term) (vs : Array (TSyntax `ssaName)) (rs : Array (TSyntax `ssaRegion)) => do
      let args ← vs.mapM (reference b xs)
      let regions ← rs.mapM fun
        | `(ssaRegion| region { $r:ssaBlock }) => block b xs r
        | `(ssaRegion| isolated { $r:ssaBlock }) => block b [] r
        | r => Macro.throwErrorAt r "expected a scoped region"
      `($head $args* $regions*)
    match stx with
    | `(ssaOp| $f:ident ($vs:ssaName,*) $rs:ssaRegion*) => apply f vs.getElems rs
    | `(ssaOp| ($f:term) ($vs:ssaName,*) $rs:ssaRegion*) => apply f vs.getElems rs
    | _ =>
      let some next ← expandMacro? stx | Macro.throwErrorAt stx "unsupported SSA operation"
      operation b xs ⟨next⟩

private partial def statements (b : Term) (xs : Scope) (R : Term) (stx : TSyntax `ssaBody) : MacroM Term :=
  withRef stx <| Macro.withIncRecDepth stx do
    let bind := fun (defs : Scope) (op : TSyntax `ssaOp) (tail : TSyntax `ssaBody) => do
      let scope ← extend xs defs
      let step ← operation b xs op
      let rest ← statements b scope R tail
      `(($step : Backend.Op $b $(← context xs) $(← context defs) $R) $rest)
    match stx with
    | `(ssaBody| yield $v:ssaName) => `(Backend.yield $b $(← reference b xs v))
    | `(ssaBody| finish $op:ssaOp) => operation b xs op
    | `(ssaBody| $v:ssaName = $op:ssaOp : $A; $rest:ssaBody) =>
      bind [⟨← name v, A⟩] op rest
    | `(ssaBody| ($ps:ssaParam,*) = $op:ssaOp; $rest:ssaBody) =>
      bind (← ps.getElems.toList.mapM parameter) op rest
    | _ => Macro.throwErrorAt stx "expected a binding or terminator"

end

/-- A typed entry block. Each nested block names its own parameters. -/
scoped macro "ssa%" "[" b:term "]" "{" t:ssaBlock "}" : term => block b [] t

/-- Apply a Lean builder to typed references in a declared context.
This can construct an assertion independently of a program. -/
scoped macro "ssa_refs%" "[" b:term "]" "(" ps:ssaParam,* ")" "{" op:ssaOp "}" : term => do
  let xs ← extend [] (← ps.getElems.toList.mapM parameter)
  let result ← operation b xs op
  -- Even a constant builder must have a well-typed context.
  `(let _ : List (Backend.Ty $b) := $(← context xs); $result)

end Silmaril.SSA.BlockSyntax
