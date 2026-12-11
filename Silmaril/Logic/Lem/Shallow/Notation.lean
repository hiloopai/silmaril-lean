module

public import Silmaril.Logic.Lem.Shallow.Defs
public meta import Lean.Elab.Tactic
public meta import Silmaril.Logic.Lem.Surface.Defs
-- Inferred parameters and fixed-width catalogue entries use decimal names.
import all Init.Data.Repr
import all Silmaril.Logic.Lem.Surface.Defs
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Declarations

/-! # Scoped notation and kernel replay of literal Lem files -/

namespace Silmaril.Logic.Lem.Shallow
open Elaboration

-- These instances quote data only. The independent equality check
-- below also covers all fields of each Located node.
meta section
open Surface
deriving instance Lean.ToExpr for Position
deriving instance Lean.ToExpr for Span
deriving instance Lean.ToExpr for Located
deriving instance Lean.ToExpr for Path
deriving instance Lean.ToExpr for Param
deriving instance Lean.ToExpr for LengthNode
deriving instance Lean.ToExpr for TypeNode
deriving instance Lean.ToExpr for RangeConstraint
deriving instance Lean.ToExpr for Quantification
deriving instance Lean.ToExpr for Scheme
deriving instance Lean.ToExpr for Literal
deriving instance Lean.ToExpr for PatternNode
deriving instance Lean.ToExpr for BindingHead
deriving instance Lean.ToExpr for Binding
deriving instance Lean.ToExpr for Binder
deriving instance Lean.ToExpr for ExprNode
deriving instance Lean.ToExpr for Target
deriving instance Lean.ToExpr for Targets
deriving instance Lean.ToExpr for ModuleAction
deriving instance Lean.ToExpr for TypeBody
deriving instance Lean.ToExpr for TypeDef
deriving instance Lean.ToExpr for ValueDef
deriving instance Lean.ToExpr for Method
deriving instance Lean.ToExpr for Relation
deriving instance Lean.ToExpr for Rule
deriving instance Lean.ToExpr for Surface.Component
deriving instance Lean.ToExpr for Fixity
deriving instance Lean.ToExpr for TermRep
deriving instance Lean.ToExpr for Directive
deriving instance Lean.ToExpr for ClaimKind
deriving instance Lean.ToExpr for DeclNode
deriving instance Lean.ToExpr for File
end

public section

/-- Submit reflexivity on the right-hand side. The kernel must still
convert the left-hand side, without elaborator reduction of the link. -/
scoped elab "lem_rfl" : tactic => Lean.Elab.Tactic.liftMetaTactic1 fun g => do
  let some (_, _, rhs) := (← Lean.Meta.whnf (← g.getType)).eq? | throwError "expected equality"
  g.assign (← Lean.Meta.mkEqRefl rhs)
  return none

/-- Restate a linked goal as a native Lean proposition. The kernel
checks conversion, including every universal binder. -/
scoped macro "lem_show " p:term : tactic =>
  `(tactic| refine Eq.mpr (show _ = $p from by lem_rfl) ?_)

/-- Quote a candidate using the common parser. -/
scoped elab "lem_ast% " f:str s:str : term => do
  match Surface.parseFileNamed f.getString s.getString with
  | .error e => throwError "{f.getString}:{e.span.start.line}:{e.span.start.column}: {e.message}"
  | .ok ast => return Lean.toExpr ast

private theorem startsWith_eq (s p : String) : s.startsWith p = p.toList.isPrefixOf s.toList :=
  Bool.eq_iff_iff.mpr (String.startsWith_string_iff.trans List.isPrefixOf_iff_prefix.symm)

private theorem endsWith_eq (s p : String) : s.endsWith p = p.toList.isSuffixOf s.toList := by
  apply Bool.eq_iff_iff.mpr
  rw [← String.endsWith_toSlice, String.Slice.endsWith_string_iff, String.copy_toSlice,
    List.isSuffixOf_iff_suffix]

open Lean in
/-- Find paths from the shared frontend to string tests and optional token reads. Includes
recursor auxiliaries without depending on their generated names. -/
private meta partial def patternDeps (indices : Bool) (env : Environment) (n : Name) (seen : NameMap Bool) :
    NameMap Bool := Id.run do
  if seen.contains n || !(`Silmaril.Logic.Lem.Surface).isPrefixOf (privateToUserName n) then
    return seen
  let some (.defnInfo info) := env.find? n | return seen
  let deps := info.value.getUsedConstants
  let seen := deps.foldl (fun acc k => patternDeps indices env k acc) (seen.insert n false)
  return seen.insert n (deps.any fun k =>
    (indices && k == ``GetElem?.getElem?) || k == ``String.contains ||
      k == ``String.startsWith || k == ``String.endsWith || seen.getD k false)

open Lean Elab Tactic in
local elab "expand_pattern_tests" : tactic => do
  let deps := patternDeps false (← getEnv) ``Surface.parseFileNamed {}
  let goal ← getMainGoal
  let type ← Meta.deltaExpand (← goal.getType) (fun n => deps.getD n false)
  replaceMainGoal [← goal.replaceTargetDefEq type]

/-- Infer the proposition by rewriting string operations in the actual
parser equation. Share the equivalence across all literal proofs. -/
private def parseCheck (file text : String) (r : Except Surface.Diagnostic Surface.File) :
    {q : Prop // q ↔ Surface.parseFileNamed file text = r} :=
  ⟨_, by expand_pattern_tests; simp only [String.contains_char_eq, startsWith_eq, endsWith_eq]; rfl⟩

/-- Check a proposed parse, including every source span. -/
scoped elab "lem_parse" : tactic => do
  unless (← Lean.getConstInfo ``Surface.parseFileNamed).hasValue do
    throwError "literal replay needs `import all Silmaril.Logic.Lem.Shallow.Notation`"
  Lean.Elab.Tactic.evalTactic (← `(tactic| (apply (parseCheck _ _ _).property.mp; lem_rfl)))

/-- Parse and certify one original text per filename. -/
scoped macro "lem_files% " "[" files:(str " => " str),* "]" : term => do
  let mut p ← `(Parsed.empty)
  for pair in files.getElems.reverse do
    let f : Lean.TSyntax `str := ⟨pair.raw[0]⟩
    let s : Lean.TSyntax `str := ⟨pair.raw[2]⟩
    p ← `(Parsed.cons $f $s (lem_ast% $f $s) (by lem_parse) $p)
  return p

/-- Use the original closed linker. -/
scoped macro "lem_basic% " p:term:max t:term:max : term =>
  `(Parsed.basic $p $t (by decide +kernel))

/-- Use an explicit policy, type model and matching hooks. -/
scoped macro "lem_link% " p:term:max " with " r:term:max D:term:max hooks:term:max : term =>
  `(Parsed.link $p $r $D $hooks (by decide +kernel))

/-- Default to HOL selection, the unit type model and no adapters. -/
scoped macro "lem_link% " p:term:max : term =>
  `(lem_link% $p with ({target := .hol} : Rules) Core.TypeModel.unit {})

/-- Continue a checked development without relinking its imports. -/
scoped macro "lem_after% " imports:term:max p:term:max hooks:term:max : term =>
  `(Parsed.after $p $imports $hooks (by decide +kernel))

/-- Select a public path at its complete, uninstantiated scheme. -/
scoped macro "lem_export% " b:term:max path:term:max s:term:max : term =>
  `((value? $b $path $s).get (by decide +kernel))

/-- Select a canonical claim. Prove its `Holds` proposition separately. -/
scoped macro "lem_claim% " b:term:max path:term:max : term =>
  `(namedClaim $b $path (by decide +kernel))

/-- Select a concrete or polymorphic obligation by its canonical source path. -/
scoped macro "lem_goal% " b:term:max path:term:max : term =>
  `(namedObligation $b $path (by decide +kernel))

/-- List the pointed carriers in scheme order. -/
scoped macro "lem_at% " v:term:max "[" args:term,* "]" : term =>
  `(Value.apply $v (#v[$args,*] : Vector HOL.Pointed _).get)

end
end Silmaril.Logic.Lem.Shallow
