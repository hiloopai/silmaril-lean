module

public import Silmaril.Logic.Lem.Surface.Parser.Patterns.Complete.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Patterns.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Boundary.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.PatternComplete

/-! # Pattern and binding completeness -/

public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

variable {ts : Array Token} {i j : Nat}

theorem patternP_complete {x n} (h : PatternSyntax ts .pat i x j) (hn : j-i ≤ n) (hf : PatternEnd ts j) :
    Reads (patternP n false) ts i x j :=
  Proofs.Logic.Lem.Surface.Parser.patternP_complete h hn hf

theorem pat_complete {x} (h : PatternSyntax ts .pat i x j) (hf : PatternEnd ts j) : Reads pat ts i x j :=
  Proofs.Logic.Lem.Surface.Parser.pat_complete h hf

theorem pat_iff {x} (hf : PatternEnd ts j) : Reads pat ts i x j ↔ PatternSyntax ts .pat i x j :=
  ⟨fun h => (pat_sound h).2.1, fun h => pat_complete h hf⟩

theorem pat_whole_iff {filename source x} (hl : tokenize filename source = .ok ts) :
    Reads pat ts 0 x (ts.size-1) ↔ PatternSyntax ts .pat 0 x (ts.size-1) := by
  obtain ⟨_,ht,_⟩ := last_eof (tokenize_stream hl)
  exact pat_iff (.inl ⟨_,ht⟩)

theorem atomicPats_complete {ps} (h : Series Eq (PatternSyntax ts .atom) i ps j) (hne : ps ≠ [])
    (hf : PatternEnd ts j) : Reads atomicPats ts i ps j :=
  Proofs.Logic.Lem.Surface.Parser.atomicPats_complete h hne hf

/-- The right-hand side starts strictly after the head. The binding itself
needs no further lookahead beyond what the right-hand side requires. -/
theorem binding_complete {rhs : P Expr} {r b flag}
    (h : BindingSyntax ts r flag i b j)
    (hp : ∀ a x, i < a → r a x j → Reads rhs ts a x j) :
    Reads (binding flag rhs) ts i b j :=
  Proofs.Logic.Lem.Surface.Parser.binding_complete h hp

end Silmaril.Logic.Lem.Surface.Parser
