module

public import Silmaril.Logic.Lem.Surface.Parser.Relations.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Schemes.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Relations
import Silmaril.Proofs.Logic.Lem.Surface.Parser.RelationsComplete

/-! # Ranges and uniqueness for inductive relation headers and clauses -/

public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

variable {ts : Array Token} {i j k : Nat}

theorem RelationSyntax.covers {x} (h : RelationSyntax ts i x j) : ∃ s, Covers ts i j s :=
  Proofs.Logic.Lem.Surface.Parser.relation_covers h

theorem RuleSyntax.covers {x} (h : RuleSyntax ts i x j) : ∃ s, Covers ts i j s :=
  Proofs.Logic.Lem.Surface.Parser.rule_covers h

theorem RelationSyntax.unique {x y} (h : RelationSyntax ts i x j) (g : RelationSyntax ts i y k) :
    x = y ∧ j = k :=
  Proofs.Logic.Lem.Surface.Parser.relation_unique h g

theorem RuleSyntax.unique {x y} (h : RuleSyntax ts i x j) (g : RuleSyntax ts i y k)
    (he : ApplicationEnd ts j) (hf : ApplicationEnd ts k) : x = y ∧ j = k :=
  Proofs.Logic.Lem.Surface.Parser.rule_unique h g he hf

end Silmaril.Logic.Lem.Surface.Parser
