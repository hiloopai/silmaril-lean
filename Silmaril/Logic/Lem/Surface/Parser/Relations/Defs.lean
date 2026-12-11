module

public import Silmaril.Logic.Lem.Surface.Parser.Schemes.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Defs

/-! # Inductive relation names and rules of Lem -/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

inductive WitnessSyntax (ts : Array Token) : Nat → Option Name → Nat → Prop where
  | none {i} : SymbolAt ts i ";" → WitnessSyntax ts i none (i+1)
  | some {i j x} : SymbolAt ts i "witness" → SymbolAt ts (i+1) "type" →
      NameSyntax ts (i+2) x j → SymbolAt ts j ";" → WitnessSyntax ts i (some x) (j+1)

inductive CheckSyntax (ts : Array Token) : Nat → Option Name → Nat → Prop where
  | none {i} : CheckSyntax ts i none i
  | some {i j x} : SymbolAt ts i "check" → NameSyntax ts (i+1) x j →
      SymbolAt ts j ";" → CheckSyntax ts i (some x) (j+1)

/-- Function lists in relation headers do not take a trailing semicolon. -/
def FunctionsSyntax (ts : Array Token) (i : Nat) (fs : List (Name × Ty)) (j : Nat) : Prop :=
  (fs = [] ∧ i = j) ∨ Separated ts ";" (TypedField ts) i fs j

inductive RelationSyntax (ts : Array Token) : Nat → Relation → Nat → Prop where
  | basic {i j k x t} : SymbolAt ts i "[" → NameSyntax ts (i+1) x j → SymbolAt ts j ":" →
      SchemeSyntax ts (j+1) t k → SymbolAt ts k "]" → RelationSyntax ts i ⟨x,t,none,none,[]⟩ (k+1)
  | extended {i j k l m n x t w c fs} : SymbolAt ts i "[" → NameSyntax ts (i+1) x j → SymbolAt ts j ":" →
      SchemeSyntax ts (j+1) t k → WitnessSyntax ts k w l → CheckSyntax ts l c m →
      FunctionsSyntax ts m fs n → SymbolAt ts n "]" → RelationSyntax ts i ⟨x,t,w,c,fs⟩ (n+1)

inductive RuleBinder (ts : Array Token) : Nat → Name × Option Ty → Nat → Prop where
  | plain {i j x} : NameSyntax ts i x j → RuleBinder ts i (x,none) j
  | typed {i j x t} : SymbolAt ts i "(" → TypedField ts (i+1) (x,t) j →
      SymbolAt ts j ")" → RuleBinder ts i (x,some t) (j+1)

inductive RuleSyntax (ts : Array Token) : Nat → Rule → Nat → Prop where
  | clause {i j k l m n x bs e r xs} : NameSyntax ts i x j → SymbolAt ts j ":" →
      SymbolAt ts (j+1) "forall" → Series Eq (RuleBinder ts) (j+2) bs k → SymbolAt ts k "." →
      ExprSyntax ts .full (k+1) e l → SymbolAt ts l "==>" → NameSyntax ts (l+1) r m →
      Series Eq (ExprSyntax ts .field) m xs n → RuleSyntax ts i ⟨x,bs,e,r,xs⟩ n

end Silmaril.Logic.Lem.Surface.Parser
