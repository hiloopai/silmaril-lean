module

public import Silmaril.Logic.Lem.Surface.Parser.Patterns.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Boundary.Defs

/-! # Lem type definition groups -/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

inductive ParamSyntax (ts : Array Token) : Nat → Param → Nat → Prop where
  | ty {i x s} : At ts i (.tyvar x) s → ParamSyntax ts i (.ty ⟨s,x⟩) (i+1)
  | length {i x s} : At ts i (.nvar x) s → ParamSyntax ts i (.length ⟨s,x⟩) (i+1)

inductive NameSection (ts : Array Token) : Nat → Option (Name × String) → Nat → Prop where
  | none {i} : NameSection ts i none i
  | some {i j x raw decoded s} : SymbolAt ts i "[" → NameSyntax ts (i+1) x j → SymbolAt ts j "=" →
      At ts (j+1) (.literal (.str raw decoded)) s → SymbolAt ts (j+2) "]" →
      NameSection ts i (some (x,raw)) (j+3)

inductive TypedField (ts : Array Token) : Nat → Name × Ty → Nat → Prop where
  | field {i j k x t} : NameSyntax ts i x j → SymbolAt ts j ":" → TypeSyntax ts .ty (j+1) t k →
      TypedField ts i (x,t) k

/-- Stars at this level separate constructor arguments. Products and
arrows inside an argument need parentheses. -/
inductive ConstructorSyntax (ts : Array Token) : Nat → Name × List Ty → Nat → Prop where
  | nullary {i j x} : NameSyntax ts i x j → ConstructorSyntax ts i (x,[]) j
  | args {i j k x xs} : NameSyntax ts i x j → SymbolAt ts j "of" →
      Separated ts "*" (TypeSyntax ts .app) (j+1) xs k → ConstructorSyntax ts i (x,xs) k

/-- Without an initial bar, a sole nullary name is an abbreviation. -/
inductive TypeBodySyntax (ts : Array Token) : Nat → TypeBody → Nat → Prop where
  | opaque {i} : TypeBodySyntax ts i .opaque i
  | synonym {i j t} : SymbolAt ts i "=" → TypeSyntax ts .ty (i+1) t j → TypeBodySyntax ts i (.abbrev t) j
  | record {i j fs} : SymbolAt ts i "=" → SymbolAt ts (i+1) "<|" → fs ≠ [] →
      Semis ts (TypedField ts) (i+2) fs j → SymbolAt ts j "|>" → TypeBodySyntax ts i (.record fs) (j+1)
  | marked {i j cs} : SymbolAt ts i "=" → SymbolAt ts (i+1) "|" →
      Separated ts "|" (ConstructorSyntax ts) (i+2) cs j → TypeBodySyntax ts i (.variant cs) j
  | variant {i j cs} : SymbolAt ts i "=" → Separated ts "|" (ConstructorSyntax ts) (i+1) cs j →
      (∀ x, cs ≠ [(x,[])]) → TypeBodySyntax ts i (.variant cs) j

inductive TypeDefSyntax (ts : Array Token) : Nat → TypeDef → Nat → Prop where
  | decl {i j k l m x ps a body} : NameSyntax ts i x j → Series Eq (ParamSyntax ts) j ps k →
      NameSection ts k a l → TypeBodySyntax ts l body m → TypeDefSyntax ts i ⟨x,ps,a,body⟩ m

/-- Exclude continuations of the type, constructor list, body or name section. -/
def TypeDefEnd (ts : Array Token) (j : Nat) : Prop :=
  TypeEnd ts j ∧ ¬ SymbolAt ts j "of" ∧ ¬ SymbolAt ts j "|" ∧ ¬ SymbolAt ts j "=" ∧ ¬ SymbolAt ts j "["

end Silmaril.Logic.Lem.Surface.Parser
