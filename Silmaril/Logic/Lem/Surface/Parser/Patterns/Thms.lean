module

public import Silmaril.Logic.Lem.Surface.Parser.Patterns.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Patterns
public import Silmaril.Logic.Lem.Surface.Parser.Types.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Patterns

/-! # Pattern and binding guarantees -/

public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

/-- Every pattern production covers exactly the consumed token interval. -/
theorem PatternSyntax.covers {lev p} (h : PatternSyntax ts lev i p j) : Covers ts i j p.span :=
  Proofs.Logic.Lem.Surface.Parser.pattern_covers h

/-- Success gives a located derivation and stops before any further cons is possible. -/
theorem pat_sound {p} (h : pat.run ⟨ts,i⟩ = .ok (p,u)) :
    u.tokens = ts ∧ PatternSyntax ts .pat i p u.index ∧ ¬ SymbolAt ts u.index "::" :=
  Proofs.Logic.Lem.Surface.Parser.pat_sound h

/-- Function parameters form a nonempty sequence of atomic patterns. -/
theorem atomicPats_sound {ps} (h : atomicPats.run ⟨ts,i⟩ = .ok (ps,u)) :
    u.tokens = ts ∧ ps ≠ [] ∧ Series Eq (PatternSyntax ts .atom) i ps u.index :=
  Proofs.Logic.Lem.Surface.Parser.atomicPats_sound h

/-- Lift an expression grammar through a recursive clause or a nonrecursive binding. -/
theorem binding_sound {recFlag rhs r b}
    (hp : ∀ i x u, rhs.run ⟨ts,i⟩ = .ok (x,u) → u.tokens = ts ∧ r i x u.index)
    (h : (binding recFlag rhs).run ⟨ts,i⟩ = .ok (b,u)) :
    u.tokens = ts ∧ BindingSyntax ts r recFlag i b u.index :=
  Proofs.Logic.Lem.Surface.Parser.binding_sound hp h

end Silmaril.Logic.Lem.Surface.Parser
