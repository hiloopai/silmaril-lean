module

public import Silmaril.Logic.Lem.Surface.Parser.Grammar.Defs
public import Silmaril.Logic.Lem.Surface.Lexer.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Length

/-! # Right-associative parsing and Lem numeric expressions -/

public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

variable {ts : Array Token} {i j : Nat} {op : String}

theorem At.source {source : String} {k s} (ht : At ts i k s) (hne : k ≠ .eof)
    (h : Lexer.Stream 0 source.toList ts.toList) : SourceAt source ts i k s :=
  Proofs.Logic.Lem.Surface.Parser.source_at h hne ht

theorem last_eof {source : String} (h : Lexer.Stream 0 source.toList ts.toList) :
    ∃ p, At ts (ts.size-1) .eof ⟨p,p⟩ ∧ p.offset = source.utf8ByteSize :=
  Proofs.Logic.Lem.Surface.Parser.last_eof h

/-- The range from one terminal through another is nonempty and in bounds. -/
theorem SourceAt.bounds {source : String} {k l a b} (ha : SourceAt source ts i k a)
    (hb : SourceAt source ts j l b) (hij : i ≤ j) (hs : Lexer.Stream 0 source.toList ts.toList) :
    a.start.offset < b.stop.offset ∧ b.stop.offset ≤ source.utf8ByteSize :=
  Proofs.Logic.Lem.Surface.Parser.span_bounds hs ha hb hij

section Chains
variable {α : Type} {p : P (Located α)} {make : Located α → Located α → α}
variable {item : Nat → Located α → Nat → Prop}

/-- Lift any sound operand parser through a right-associative tier. -/
theorem chainRight_sound
    (hs : ∀ i x u, p.run ⟨ts,i⟩ = .ok (x,u) → u.tokens = ts ∧ item i x u.index)
    {x u} (h : (chainRight p op make).run ⟨ts,i⟩ = .ok (x,u)) :
    u.tokens = ts ∧ RightChain ts item op make i x u.index ∧ ¬ SymbolAt ts u.index op :=
  Proofs.Logic.Lem.Surface.Parser.chainRight_sound hs h

/-- A following token other than the separator permits the final lookahead.
Every operand in the grammar must parse and advance the cursor. -/
theorem chainRight_complete
    (hs : ∀ i x j, item i x j → i < j ∧ Reads p ts i x j)
    {x} (h : RightChain ts item op make i x j) (hj : j < ts.size) (hf : ¬ SymbolAt ts j op) :
    Reads (chainRight p op make) ts i x j :=
  Proofs.Logic.Lem.Surface.Parser.chainRight_complete hs h hj hf

end Chains

variable {x : Length} {u : Cursor}

theorem LengthSyntax.progress {terminal level} (h : LengthSyntax terminal level i x j) : i < j :=
  Proofs.Logic.Lem.Surface.Parser.progress h

/-- Transport a derivation to a new interpretation of its non-EOF terminals. -/
theorem LengthSyntax.map {A B level} (h : LengthSyntax A level i x j)
    (f : ∀ i k s, k ≠ .eof → A i k s → B i k s) : LengthSyntax B level i x j :=
  Proofs.Logic.Lem.Surface.Parser.map_terminal h f

theorem LengthSyntax.endpoints {A level} (h : LengthSyntax A level i x j) :
    ∃ k l a b, A i k a ∧ A (j-1) l b ∧ k ≠ .eof ∧ l ≠ .eof ∧
      x.span = ⟨a.start,b.stop⟩ :=
  Proofs.Logic.Lem.Surface.Parser.endpoints h

theorem LengthSyntax.bounds {filename source level} (hs : tokenize filename source = .ok ts)
    (h : LengthSyntax (SourceAt source ts) level i x j) :
    i < j ∧ j < ts.size ∧ x.span.start.offset < x.span.stop.offset ∧
      x.span.stop.offset ≤ source.utf8ByteSize :=
  Proofs.Logic.Lem.Surface.Parser.length_bounds hs h

/-- No lexer or well-formedness hypothesis on the input array. -/
theorem length_sound (h : length.run ⟨ts,i⟩ = .ok (x,u)) :
    u.tokens = ts ∧ LengthSyntax (At ts) .sum i x u.index ∧
      ¬ SymbolAt ts u.index "*" ∧ ¬ SymbolAt ts u.index "+" :=
  Proofs.Logic.Lem.Surface.Parser.length_sound h

/-- The input-derived recursion bound suffices for any grammatical interval
followed by a token other than the two operators. -/
theorem length_complete (h : LengthSyntax (At ts) .sum i x j)
    (hj : j < ts.size) (hm : ¬ SymbolAt ts j "*") (hp : ¬ SymbolAt ts j "+") :
    Reads length ts i x j :=
  Proofs.Logic.Lem.Surface.Parser.length_complete h hj hm hp

/-- Exact characterization of the public parser, including the remaining cursor. -/
theorem length_source_iff {filename source} (h : tokenize filename source = .ok ts) :
    length.run ⟨ts,i⟩ = .ok (x,u) ↔
      u.tokens = ts ∧ LengthSyntax (SourceAt source ts) .sum i x u.index ∧
        ¬ SymbolAt ts u.index "*" ∧ ¬ SymbolAt ts u.index "+" :=
  Proofs.Logic.Lem.Surface.Parser.length_source_iff h

/-- A whole numeric expression ends immediately before EOF. -/
theorem length_whole_iff {filename source} (h : tokenize filename source = .ok ts) :
    Reads length ts 0 x (ts.size-1) ↔ LengthSyntax (SourceAt source ts) .sum 0 x (ts.size-1) :=
  Proofs.Logic.Lem.Surface.Parser.length_whole_iff h

end Silmaril.Logic.Lem.Surface.Parser
