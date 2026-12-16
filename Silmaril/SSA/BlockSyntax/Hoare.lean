module

public import Silmaril.Logic.Hoare.Typed.Thms
public import Silmaril.SSA.BlockSyntax.Defs

/-!
# Annotated programs for a chosen typed Hoare logic

These quotations construct ordinary propositions. In the named form,
both assertions have access to the entry parameters only. A postcondition
builder interprets results according to the chosen logic.
-/

public meta section

namespace Silmaril.SSA.BlockSyntax

open Lean Silmaril.Logic.Hoare.Typed

/-- Check an input assertion independently of the program. -/
scoped macro "ssa_pre%" "[" L:term "," i:term "]" "{" p:term "}" : term =>
  `(($p : HoareLogic.Pre $L $i))

/-- A postcondition may mention both the entry context and the exit index. -/
scoped macro "ssa_post%" "[" L:term "," i:term "," o:term "]" "{" q:term "}" : term =>
  `(($q : HoareLogic.Post $L $i $o))

declare_syntax_cat ssaLogic
syntax "[" term "]" : ssaLogic
syntax "[" term "," term "," term "]" : ssaLogic

declare_syntax_cat ssaTriple
syntax "{" &"requires" term ";" term ";" &"ensures" term "}" : ssaTriple
syntax &"using" term:max "{" "^" ident "(" ssaParam,* ")" ":" term "=>"
  &"requires" ssaOp ";" ssaBody ";" &"ensures" ssaOp "}" : ssaTriple

/-- Expand a contract into its input assertion, program and output assertion.
Alternative judgments can reuse the two surface forms and their scope rules. -/
def expandTriple (t : TSyntax `ssaTriple) : MacroM (Term × Term × Term) :=
  match t with
  | `(ssaTriple| { requires $p; $c; ensures $q }) => pure (p, c, q)
  | `(ssaTriple| using $b { ^$label:ident ($ps:ssaParam,*) : $R =>
        requires $p:ssaOp; $body:ssaBody; ensures $q:ssaOp }) => do
    let pre ← `(ssa_refs%[$b] ($ps,*) { $p })
    let code ← `(ssa%[$b] { ^$label:ident ($ps,*) : $R => $body })
    let post ← `(ssa_refs%[$b] ($ps,*) { $q })
    pure (pre, code, post)
  | _ => Macro.throwUnsupported

private def triple (judgment : Term) (l : TSyntax `ssaLogic) (t : TSyntax `ssaTriple) :
    MacroM Term := do
  let (p, c, q) ← expandTriple t
  match l with
  | `(ssaLogic| [$L]) => `($judgment $L $p $c $q)
  | `(ssaLogic| [$L, $i, $o]) => `($judgment $L (i := $i) (o := $o) $p $c $q)
  | _ => Macro.throwUnsupported

/-- State partial correctness. The logic supplies the safety policy. -/
scoped macro "ssa_partial%" l:ssaLogic t:ssaTriple : term => do
  triple (← `(PartialCorrectness)) l t

/-- State partial correctness together with the logic's must condition. -/
scoped macro "ssa_total%" l:ssaLogic t:ssaTriple : term => do
  triple (← `(TotalCorrectness)) l t

scoped macro "partial%" l:ssaLogic t:ssaTriple : term => `(ssa_partial% $l $t)
scoped macro "total%" l:ssaLogic t:ssaTriple : term => `(ssa_total% $l $t)

end Silmaril.SSA.BlockSyntax
