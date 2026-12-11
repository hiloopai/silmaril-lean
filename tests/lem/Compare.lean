module

public import Lean.Data.Json
public import Silmaril.Logic.Lem.Surface.Defs
public import Silmaril.Logic.Lem.Surface.Lexer.Defs
meta import Silmaril.Logic.Lem.Surface.Lexer.Defs
meta import Silmaril.Logic.Lem.Surface.Defs
import Silmaril.Logic.Lem.Surface.Tests
meta import Silmaril.Logic.Lem.Surface.Tests

/-! Test-only projection for comparison with the reference parser. -/

open Silmaril.Logic.Lem.Surface
open Lean (ToJson toJson)

public instance {α : Type} [ToJson α] : ToJson (Located α) := ⟨fun x => toJson x.val⟩
public instance : ToJson Path := ⟨fun p => toJson (p.root :: p.rest)⟩

deriving instance ToJson for Param, LengthNode, TypeNode, RangeConstraint, Quantification,
  Scheme, Literal, PatternNode, BindingHead, Binding, Binder, ExprNode, Target, Targets,
  Position, Span, Lexer.Kind, Lexer.Gap, Lexer.Token,
  ModuleAction, TypeBody, TypeDef, ValueDef, Method, Relation, Rule, Component, Fixity,
  TermRep, Directive, ClaimKind, DeclNode

private def emit (source : String) : IO Unit :=
  match parseFile source with
  | .error _ => IO.println "null"
  | .ok file => IO.println (toJson file.decls).compress

private def range (s : Span) : Lean.Json := toJson (s.start.offset, s.stop.offset)

-- The AST intentionally leaves separators in the source. Index the
-- immediately preceding token's end, even across comments and directives.
private def separators (ts : Array Lexer.Token) : Std.HashSet Nat := Id.run do
  let mut ends := {}
  let mut last := 0
  for t in ts do
    if t.kind == .sym ";;" then ends := ends.insert last
    last := t.span.stop.offset
  return ends

private def site (ends : Std.HashSet Nat) (s : Span) (d : DeclNode) : Lean.Json :=
  let content := match d with
    | .moduleDef x ds => [range x.span, toJson (ds.map fun n => site ends n.span n.val)]
    | .moduleAlias x _ => [range x.span]
    | .classDef _ x _ ms => [range x.span, toJson (ms.map fun m => (range m.name.span, range m.ty.span))]
    | .spec x _ sch => [range x.span, range sch.body.span]
    | _ => []
  toJson (range s :: toJson (ends.contains s.stop.offset) :: content)
termination_by d
decreasing_by
  have h := List.sizeOf_lt_of_mem (show n ∈ ds by assumption)
  cases n; simp at h ⊢; omega

private def sites (source : String) : Option (List Lean.Json) := do
  let f ← (parseFile source).toOption
  let ts ← (Lexer.tokenize f.filename source).toOption
  let ends := separators ts
  return f.decls.map fun d => site ends d.span d.val

public def main (args : List String) : IO Unit := do
  if let "--sites" :: paths := args then
    for path in paths do IO.println (toJson (sites (← IO.FS.readFile path))).compress
    return
  if let "--lex" :: paths := args then
    for path in paths do
      IO.println (toJson (Lexer.tokenize "" (← IO.FS.readFile path)).toOption).compress
    return
  IO.println (toJson (Tests.positive, Tests.negative)).compress
  for source in Tests.positive ++ Tests.negative do emit source
  for path in args do emit (← IO.FS.readFile path)
