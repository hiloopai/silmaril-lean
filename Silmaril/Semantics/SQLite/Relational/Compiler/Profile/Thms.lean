module

public import Silmaril.Semantics.SQLite.Relational.Compiler.Profile.Defs

/-!
# Theorems for high-level SQLite query profiles

The facts here keep syntactic/domain inclusion separate from semantic
specification soundness.  They require explicit AST preservation and explicit
semantic inclusion; no theorem says that changing a lexer, keyword table or
fallback branch is automatically monotone.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Compiler.Profile

namespace HighLevelImpl

variable {Text AST DB Result : Type}

/-- Syntactic inclusion yields inclusion of successful parse graphs. -/
theorem parseGraph_refines_of_syntacticExtends
    {narrower wider : HighLevelImpl Text AST DB Result}
    (h : SyntacticExtends narrower wider) :
    (parseGraph narrower).Refines (parseGraph wider) := by
  intro _ text ast accepted
  exact h accepted

/-- Text-level observations are preserved when the wider parser preserves old
ASTs and the wider semantics includes the corresponding AST observations. -/
theorem denote_refines_of_extends
    {narrower wider : HighLevelImpl Text AST DB Result}
    (syntaxExtends : SyntacticExtends narrower wider)
    (semanticsExtends : SemanticsExtendsOnAccepted narrower wider) :
    (denote narrower).Refines (denote wider) := by
  intro db text result observed
  rcases observed with ⟨ast, parsed, seen⟩
  exact ⟨ast, syntaxExtends parsed, semanticsExtends parsed seen⟩

/-- If two profiles parse a text to the same AST and use the same AST relation,
then they agree on that common query. -/
theorem agreesOnCommon_of_sameSemantics
    (parserLeft parserRight : Silmaril.SQLite.Relational.Compiler.NarrowParserSig Text AST)
    (semantics : Silmaril.Relational.QueryRel DB AST Result) :
    AgreesOnCommon
      ({ parser := parserLeft, semantics := semantics } : HighLevelImpl Text AST DB Result)
      ({ parser := parserRight, semantics := semantics } : HighLevelImpl Text AST DB Result) := by
  intro db text common result
  constructor
  · intro observed
    rcases observed with ⟨ast, parsedLeft, seen⟩
    rcases common with ⟨commonAst, commonLeft, commonRight⟩
    have same : ast = commonAst := Option.some.inj (parsedLeft.symm.trans commonLeft)
    subst ast
    exact ⟨commonAst, commonRight, seen⟩
  · intro observed
    rcases observed with ⟨ast, parsedRight, seen⟩
    rcases common with ⟨commonAst, commonLeft, commonRight⟩
    have same : ast = commonAst := Option.some.inj (parsedRight.symm.trans commonRight)
    subst ast
    exact ⟨commonAst, commonLeft, seen⟩

end HighLevelImpl

end Silmaril.SQLite.Relational.Compiler.Profile
