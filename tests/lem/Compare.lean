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

public def main (args : List String) : IO Unit := do
  if let "--lex" :: paths := args then
    for path in paths do
      IO.println (toJson (Lexer.tokenize "" (← IO.FS.readFile path)).toOption).compress
    return
  IO.println (toJson (Tests.positive, Tests.negative)).compress
  for source in Tests.positive ++ Tests.negative do emit source
  for path in args do emit (← IO.FS.readFile path)
