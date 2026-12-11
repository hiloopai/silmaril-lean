module

public import Silmaril.Logic.Lem.Surface.Parser.Types.Defs

/-! # Located Lem patterns and binding heads -/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

/-- Semicolon-separated items, with an optional final semicolon only after an item. -/
inductive Semis {α} (ts : Array Token) (item : Nat → α → Nat → Prop) :
    Nat → List α → Nat → Prop where
  | nil {i} : Semis ts item i [] i
  | last {i j x} : item i x j → Semis ts item i [x] j
  | more {i j k x xs} : item i x j → SymbolAt ts j ";" → Semis ts item (j+1) xs k →
      Semis ts item i (x::xs) k

set_option inductive.autoPromoteIndices false in
inductive Assignment {α} (ts : Array Token) (item : Nat → α → Nat → Prop) :
    Nat → Path × α → Nat → Prop where
  | field {i j k p x} : PathSyntax ts i p j → SymbolAt ts j "=" → item (j+1) x k →
      Assignment ts item i (p,x) k

inductive PatternLevel where
  | atom | app | pat

/-- The three pattern tiers of Lem. Constructor application takes atomic arguments.
The left side of cons cannot contain an unparenthesized cons. -/
inductive PatternSyntax (ts : Array Token) : PatternLevel → Nat → Pattern → Nat → Prop where
  | wild {i s} : At ts i (.sym "_") s → PatternSyntax ts .atom i ⟨s,.wild⟩ (i+1)
  | lit {i s x} : At ts i (.literal x) s → PatternSyntax ts .atom i ⟨s,.lit x⟩ (i+1)
  | unit {i l r} : At ts i (.sym "(") l → At ts (i+1) (.sym ")") r →
      PatternSyntax ts .atom i ⟨⟨l.start,r.stop⟩,.lit .unit⟩ (i+2)
  | id {i j s p} : PathSyntax ts i p j → Covers ts i j s →
      PatternSyntax ts .atom i ⟨s,.app p []⟩ j
  | add {i j x text n r} : NameSyntax ts i x j → SymbolAt ts j "+" →
      At ts (j+1) (.literal (.num text n)) r → text.toList.all Char.isDigit = true →
      PatternSyntax ts .atom i ⟨⟨x.span.start,r.stop⟩,.add x n⟩ (j+2)
  | paren {i j l r p} : At ts i (.sym "(") l → PatternSyntax ts .pat (i+1) p j →
      At ts j (.sym ")") r → PatternSyntax ts .atom i ⟨⟨l.start,r.stop⟩,.paren p⟩ (j+1)
  | alias {i j k l r p x} : At ts i (.sym "(") l → PatternSyntax ts .pat (i+1) p j →
      SymbolAt ts j "as" → NameSyntax ts (j+1) x k → At ts k (.sym ")") r →
      PatternSyntax ts .atom i ⟨⟨l.start,r.stop⟩,.alias p x⟩ (k+1)
  | typed {i j k l r p t} : At ts i (.sym "(") l → PatternSyntax ts .pat (i+1) p j →
      SymbolAt ts j ":" → TypeSyntax ts .ty (j+1) t k → At ts k (.sym ")") r →
      PatternSyntax ts .atom i ⟨⟨l.start,r.stop⟩,.typed p t⟩ (k+1)
  | tuple {i j k l r p ps} : At ts i (.sym "(") l → PatternSyntax ts .pat (i+1) p j →
      ps ≠ [] → Series (Separator ts ",") (PatternSyntax ts .pat) j ps k → At ts k (.sym ")") r →
      PatternSyntax ts .atom i ⟨⟨l.start,r.stop⟩,.tuple (p::ps)⟩ (k+1)
  | list {i j l r ps} : At ts i (.sym "[") l → Semis ts (PatternSyntax ts .pat) (i+1) ps j →
      At ts j (.sym "]") r → PatternSyntax ts .atom i ⟨⟨l.start,r.stop⟩,.list ps⟩ (j+1)
  | record {i j l r fs} : At ts i (.sym "<|") l → fs ≠ [] →
      Semis ts (Assignment ts (PatternSyntax ts .pat)) (i+1) fs j → At ts j (.sym "|>") r →
      PatternSyntax ts .atom i ⟨⟨l.start,r.stop⟩,.record fs⟩ (j+1)
  | vector {i j l r ps} : At ts i (.sym "[|") l → ps ≠ [] →
      Semis ts (PatternSyntax ts .atom) (i+1) ps j → At ts j (.sym "|]") r →
      PatternSyntax ts .atom i ⟨⟨l.start,r.stop⟩,.vector ps⟩ (j+1)
  | concat {i j l r ps} : At ts i (.sym "[|") l → 2 ≤ ps.length →
      Series Eq (PatternSyntax ts .atom) (i+1) ps j → At ts j (.sym "|]") r →
      PatternSyntax ts .atom i ⟨⟨l.start,r.stop⟩,.vectorConcat ps⟩ (j+1)
  | simple {i j p} : PatternSyntax ts .atom i p j → PatternSyntax ts .app i p j
  | apply {i j k id ps s} : PathSyntax ts i id j → Series Eq (PatternSyntax ts .atom) j ps k →
      Covers ts i k s → PatternSyntax ts .app i ⟨s,.app id ps⟩ k
  | pat {i j p} : PatternSyntax ts .app i p j → PatternSyntax ts .pat i p j
  | cons {i j k p q} : PatternSyntax ts .app i p j → SymbolAt ts j "::" →
      PatternSyntax ts .pat (j+1) q k → PatternSyntax ts .pat i (join PatternNode.cons p q) k

/-- A bare unqualified application with arguments binds a function.
Any other nonrecursive left side binds a pattern. -/
inductive HeadSyntax (ts : Array Token) : Bool → Nat → BindingHead → Nat → Prop where
  | function {recFlag i j k f ps} : NameSyntax ts i f j → ps ≠ [] →
      Series Eq (PatternSyntax ts .atom) j ps k → HeadSyntax ts recFlag i (.function f ps) k
  | value {i j p} : PatternSyntax ts .pat i p j →
      (∀ f x xs, p.val ≠ .app ⟨f,[]⟩ (x::xs)) → HeadSyntax ts false i (.value p) j

inductive AnnotationSyntax (ts : Array Token) : Nat → Option Ty → Nat → Prop where
  | none {i} : AnnotationSyntax ts i none i
  | some {i j t} : SymbolAt ts i ":" → TypeSyntax ts .ty (i+1) t j →
      AnnotationSyntax ts i (some t) j

-- Keep the starting index variable when nesting this judgment inside the expression grammar.
set_option inductive.autoPromoteIndices false in
inductive BindingSyntax (ts : Array Token) (rhs : Nat → Expr → Nat → Prop) (recursive : Bool) :
    Nat → Binding Expr → Nat → Prop where
  | bind {i j k l h a e} : HeadSyntax ts recursive i h j → AnnotationSyntax ts j a k →
      SymbolAt ts k "=" → rhs (k+1) e l → BindingSyntax ts rhs recursive i ⟨h,a,e⟩ l

end Silmaril.Logic.Lem.Surface.Parser
