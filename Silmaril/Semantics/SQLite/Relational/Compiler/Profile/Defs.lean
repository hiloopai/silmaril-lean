module

public import Silmaril.Semantics.SQLite.Relational.Compiler.Defs

/-!
# High-level SQLite query profiles

This module packages a narrow parser with an independent relational AST
semantics.  It is deliberately syntactic: parser growth is ordered only by an
explicit AST-preserving inclusion proof.  Adding keywords, reserved-word rules or
fallback grammar branches is not assumed to be monotone, because those changes
can make an old input parse to a different AST or stop parsing at all.

`NarrowParserSig.parse? = none` remains the abstract unsupported/UB case for a
profile.  Malformed syntax, invalid statements admitted by a broader parser, and
runtime SQL errors belong in the chosen result type of the parser or semantics;
they are not conflated with profile unsupportedness here.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Compiler.Profile

open Silmaril.Relational (QueryRel)
open Silmaril.SQLite.Relational.Compiler (NarrowParserSig)

/-- A high-level implementation profile: a narrow parser into ASTs and an
independent relational semantics for those ASTs. -/
structure HighLevelImpl (Text AST DB Result : Type) where
  parser : NarrowParserSig Text AST
  semantics : QueryRel DB AST Result

namespace HighLevelImpl

variable {Text AST DB Result : Type}

/-- Text-level graph of a high-level implementation. Unsupported inputs
(`parse? = none`) have no observations at this abstract layer. -/
def denote (impl : HighLevelImpl Text AST DB Result) : QueryRel DB Text Result :=
  fun db text result => ∃ ast, impl.parser.parse? text = some ast ∧ impl.semantics db ast result

/-- The successful parse graph, separated from semantic soundness. -/
def parseGraph (impl : HighLevelImpl Text AST DB Result) : QueryRel Unit Text AST :=
  fun _ text ast => impl.parser.parse? text = some ast

/-- AST-preserving syntactic/domain inclusion.  This is stronger than merely
saying the wider parser is non-`none`: it rules out ambiguity/fallback changes on
old inputs. -/
def SyntacticExtends (narrower wider : HighLevelImpl Text AST DB Result) : Prop :=
  ∀ {text ast}, narrower.parser.parse? text = some ast → wider.parser.parse? text = some ast

/-- Semantic inclusion for observations of queries already accepted by the
narrower parser.  This is a separate obligation from syntactic inclusion. -/
def SemanticsExtendsOnAccepted (narrower wider : HighLevelImpl Text AST DB Result) : Prop :=
  ∀ {db text ast result},
    narrower.parser.parse? text = some ast →
    narrower.semantics db ast result →
    wider.semantics db ast result

/-- A fragment predicate for inputs parsed by both profiles to the same AST. -/
def CommonAccepted (left right : HighLevelImpl Text AST DB Result) (_db : DB) (text : Text) : Prop :=
  ∃ ast, left.parser.parse? text = some ast ∧ right.parser.parse? text = some ast

/-- Observable agreement on common accepted queries. -/
def AgreesOnCommon (left right : HighLevelImpl Text AST DB Result) : Prop :=
  (denote left).AgreesOn (CommonAccepted left right) (denote right)

end HighLevelImpl

end Silmaril.SQLite.Relational.Compiler.Profile
