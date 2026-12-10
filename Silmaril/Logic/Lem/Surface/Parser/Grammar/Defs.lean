module

public import Silmaril.Logic.Lem.Surface.Parser.Types
public import Silmaril.Logic.Lem.Surface.Lexer.Source.Defs

/-! # Token intervals and the Lem numeric expression grammar -/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

/-- Position in the token array, kind and source span of a grammar terminal. -/
def At (ts : Array Token) (i : Nat) (k : Kind) (s : Span) : Prop :=
  ∃ g, ts[i]? = some ⟨k, s, g⟩

/-- A terminal with a nonempty range and its spelling in the physical file. -/
def SourceAt (source : String) (ts : Array Token) (i : Nat) (k : Kind) (s : Span) : Prop :=
  At ts i k s ∧ ∃ xs, Slice source s xs ∧ xs ≠ [] ∧ Spelling k xs

def SymbolAt (ts : Array Token) (i : Nat) (op : String) : Prop :=
  ∃ s, At ts i (.sym op) s

/-- A binary production includes the whole span from its left to its right operand. -/
def join {α} (make : Located α → Located α → α) (l r : Located α) : Located α :=
  ⟨⟨l.span.start, r.span.stop⟩, make l r⟩

/-- Nonempty sequences with a single separator, associated to the right. -/
inductive RightChain {α} (ts : Array Token) (item : Nat → Located α → Nat → Prop)
    (op : String) (make : Located α → Located α → α) : Nat → Located α → Nat → Prop where
  | one {i x j} : item i x j → RightChain ts item op make i x j
  | more {i x j y k} : item i x j → SymbolAt ts j op → RightChain ts item op make (j+1) y k →
      RightChain ts item op make i (join make x y) k

/-- A run on a fixed array, with the token interval [i,j). -/
def Reads {α} (p : P α) (ts : Array Token) (i : Nat) (x : α) (j : Nat) : Prop :=
  p.run ⟨ts,i⟩ = .ok (x,⟨ts,j⟩)

inductive LengthLevel where
  | atom | product | sum

/-- The productions atomic_nexp, star_nexp and nexp of Lem's parser.mly.
The arguments after the level are the starting index, located tree, and
exclusive ending index. No parser or budget occurs in the grammar. -/
inductive LengthSyntax (terminal : Nat → Kind → Span → Prop) :
    LengthLevel → Nat → Length → Nat → Prop where
  | var {i x s} : terminal i (.nvar x) s → LengthSyntax terminal .atom i ⟨s,.var x⟩ (i+1)
  | const {i text n s} : terminal i (.literal (.num text n)) s → text.toList.all Char.isDigit = true →
      LengthSyntax terminal .atom i ⟨s,.const n⟩ (i+1)
  | paren {i j l r x} : terminal i (.sym "(") l → LengthSyntax terminal .sum (i+1) x j →
      terminal j (.sym ")") r →
      LengthSyntax terminal .atom i ⟨⟨l.start,r.stop⟩,.paren x⟩ (j+1)
  | product {i x j} : LengthSyntax terminal .atom i x j → LengthSyntax terminal .product i x j
  | times {i x j s y k} : LengthSyntax terminal .atom i x j → terminal j (.sym "*") s →
      LengthSyntax terminal .product (j+1) y k →
      LengthSyntax terminal .product i (join LengthNode.times x y) k
  | sum {i x j} : LengthSyntax terminal .product i x j → LengthSyntax terminal .sum i x j
  | plus {i x j s y k} : LengthSyntax terminal .product i x j → terminal j (.sym "+") s →
      LengthSyntax terminal .sum (j+1) y k →
      LengthSyntax terminal .sum i (join LengthNode.plus x y) k

end Silmaril.Logic.Lem.Surface.Parser
