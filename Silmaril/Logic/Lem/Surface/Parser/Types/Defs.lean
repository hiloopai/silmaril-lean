module

public import Silmaril.Logic.Lem.Surface.Parser.Grammar.Defs

/-! # Located names and type productions of Lem -/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

/-- Both endpoints of a nonempty token interval, excluding EOF. -/
def Covers (ts : Array Token) (i j : Nat) (s : Span) : Prop :=
  i < j ∧ ∃ k l a b, At ts i k a ∧ At ts (j-1) l b ∧
    k ≠ .eof ∧ l ≠ .eof ∧ s = ⟨a.start,b.stop⟩

/-- Intervals between successive items can be empty or contain a separator. -/
inductive Series {α} (sep : Nat → Nat → Prop) (item : Nat → α → Nat → Prop) :
    Nat → List α → Nat → Prop where
  | nil {i} : Series sep item i [] i
  | cons {i j k l x xs} : sep i j → item j x k → Series sep item k xs l →
      Series sep item i (x::xs) l

def Separator (ts : Array Token) (op : String) (i j : Nat) : Prop :=
  SymbolAt ts i op ∧ j = i+1

/-- Nonempty separated items without a trailing separator. -/
def Separated {α} (ts : Array Token) (op : String) (r : Nat → α → Nat → Prop)
    (i : Nat) (xs : List α) (j : Nat) : Prop :=
  ∃ x ys k, xs = x::ys ∧ r i x k ∧ Series (Separator ts op) r k ys j

/-- The gap rule for prefix operators, including the special spacing of stars. -/
def PrefixSpacing (op : String) (l r : Gap) : Prop :=
  (l = .adjacent ∧ r = .adjacent) ∨
    (l = .space ∧ r = .space ∧ (op.startsWith "*" || op.endsWith "*") = true)

inductive NameSyntax (ts : Array Token) : Nat → Name → Nat → Prop where
  | plain {i s x} : At ts i (.name x) s → NameSyntax ts i ⟨s,x⟩ (i+1)
  | infixName {i a b c op l r} : At ts i (.sym "(") a →
      ts[i+1]? = some ⟨.sym op,b,l⟩ → ts[i+2]? = some ⟨.sym ")",c,r⟩ →
      (infixInfo op).isSome = true → PrefixSpacing op l r →
      NameSyntax ts i ⟨⟨a.start,c.stop⟩,op⟩ (i+3)

def PathSyntax (ts : Array Token) (i : Nat) (p : Path) (j : Nat) : Prop :=
  ∃ k, NameSyntax ts i p.root k ∧ Series (Separator ts ".") (NameSyntax ts) k p.rest j

inductive TypeLevel where
  | atom | arg | app | product | ty

/-- The positive productions of parser.mly. Only names and backend heads
take arguments. A product is a flat tuple and arrows associate to the right. -/
inductive TypeSyntax (ts : Array Token) : TypeLevel → Nat → Ty → Nat → Prop where
  | wild {i s} : At ts i (.sym "_") s → TypeSyntax ts .atom i ⟨s,.wild⟩ (i+1)
  | var {i s x} : At ts i (.tyvar x) s → TypeSyntax ts .atom i ⟨s,.var x⟩ (i+1)
  | named {i j s p} : PathSyntax ts i p j → Covers ts i j s → TypeSyntax ts .atom i ⟨s,.app p []⟩ j
  | backend {i s x} : At ts i (.backend x) s → TypeSyntax ts .atom i ⟨s,.backend x []⟩ (i+1)
  | paren {i j l r t} : At ts i (.sym "(") l → TypeSyntax ts .ty (i+1) t j → At ts j (.sym ")") r →
      TypeSyntax ts .atom i ⟨⟨l.start,r.stop⟩,.paren t⟩ (j+1)
  | typeArg {i t j} : TypeSyntax ts .atom i t j → TypeSyntax ts .arg i t j
  | lengthArg {i n j} : LengthSyntax (At ts) .atom i n j → TypeSyntax ts .arg i ⟨n.span,.length n⟩ j
  | simple {i t j} : TypeSyntax ts .atom i t j → TypeSyntax ts .app i t j
  | applyName {i j k s p args} : PathSyntax ts i p j → Series Eq (TypeSyntax ts .arg) j args k →
      Covers ts i k s → TypeSyntax ts .app i ⟨s,.app p args⟩ k
  | applyBackend {i k a s x args} : At ts i (.backend x) a →
      Series Eq (TypeSyntax ts .arg) (i+1) args k → Covers ts i k s →
      TypeSyntax ts .app i ⟨s,.backend x args⟩ k
  | product {i t j} : TypeSyntax ts .app i t j → TypeSyntax ts .product i t j
  | tuple {i j k s t rest} : TypeSyntax ts .app i t j → rest ≠ [] →
      Series (Separator ts "*") (TypeSyntax ts .app) j rest k → Covers ts i k s →
      TypeSyntax ts .product i ⟨s,.tuple (t::rest)⟩ k
  | ty {i t j} : TypeSyntax ts .product i t j → TypeSyntax ts .ty i t j
  | arrow {i j k t u} : TypeSyntax ts .product i t j → SymbolAt ts j "->" →
      TypeSyntax ts .ty (j+1) u k → TypeSyntax ts .ty i (join TypeNode.arrow t u) k

end Silmaril.Logic.Lem.Surface.Parser
