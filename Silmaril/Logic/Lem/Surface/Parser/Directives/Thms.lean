module

public import Silmaril.Logic.Lem.Surface.Parser.Directives.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Directives
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Directives
import Silmaril.Proofs.Logic.Lem.Surface.Parser.DirectiveComplete
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Targets

/-! # Lem directive and target syntax -/

public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

theorem targets_sound {f} (h : targets.run ⟨ts,i⟩ = .ok (f,u)) :
    u.tokens = ts ∧ TargetsSyntax ts i f u.index :=
  Proofs.Logic.Lem.Surface.Parser.targets_sound h

theorem targets_complete {f} (h : TargetsSyntax ts i f j)
    (hne : ¬ SymbolAt ts j "non_exec") (hpos : ¬ SymbolAt ts j "{") (hneg : ¬ SymbolAt ts j "~{") :
    Reads targets ts i f j :=
  Proofs.Logic.Lem.Surface.Parser.targets_complete h hne hpos hneg

theorem DirectiveSyntax.covers {d} (h : DirectiveSyntax ts i d j) : ∃ s, Covers ts i j s :=
  Proofs.Logic.Lem.Surface.Parser.directive_cover h

theorem directive_sound {d} (h : directive.run ⟨ts,i⟩ = .ok (d,u)) :
    u.tokens = ts ∧ DirectiveSyntax ts i d u.index :=
  Proofs.Logic.Lem.Surface.Parser.directive_sound h

/-- The interval starts immediately after `declare`. -/
theorem directive_complete {d} (h : DirectiveSyntax ts i d j) (hf : DirectiveEnd ts j) :
    Reads directive ts i d j :=
  Proofs.Logic.Lem.Surface.Parser.directive_complete h hf

theorem directive_iff {d} (hf : DirectiveEnd ts j) : Reads directive ts i d j ↔ DirectiveSyntax ts i d j :=
  ⟨fun h => (directive_sound h).2,fun h => directive_complete h hf⟩

end Silmaril.Logic.Lem.Surface.Parser
