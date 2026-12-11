module

public import Silmaril.Logic.Lem.Surface.Parser.Types.Defs

/-! # A whole-file fragment for Lem modules and unquantified specifications -/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

/-- Symbol tokens reserved for forms outside this fragment. -/
def moduleExclusions : List String :=
  ["let", "type", "class", "instance", "default_instance", "indreln", "declare",
   "assert", "lemma", "theorem", "forall", "non_exec", "{", "~{"]

/-- Exclude other declaration keywords, quantification and target filters.
This test inspects symbol tokens only. It does not check syntax. -/
def moduleFragment (ts : Array Token) : Bool :=
  ts.toList.all fun t => match t.kind with
    | .sym s => !moduleExclusions.contains s
    | _ => true

inductive AsciiSyntax (ts : Array Token) : Nat → Option String → Nat → Prop where
  | none {i} : AsciiSyntax ts i none i
  | some {i x s} : SymbolAt ts i "[" → At ts (i+1) (.backend x) s → SymbolAt ts (i+2) "]" →
      AsciiSyntax ts i (some x) (i+3)

inductive ActionSyntax (ts : Array Token) : Nat → ModuleAction → Nat → Prop where
  | openOnly {i} : SymbolAt ts i "open" → ActionSyntax ts i .openOnly (i+1)
  | includeOnly {i} : SymbolAt ts i "include" → ActionSyntax ts i .includeOnly (i+1)
  | importOnly {i} : SymbolAt ts i "import" → ActionSyntax ts i .importOnly (i+1)
  | openImport {i} : SymbolAt ts i "open" → SymbolAt ts (i+1) "import" →
      ActionSyntax ts i .openImport (i+2)
  | includeImport {i} : SymbolAt ts i "include" → SymbolAt ts (i+1) "import" →
      ActionSyntax ts i .includeImport (i+2)

def BackendSyntax (ts : Array Token) (i : Nat) (x : String) (j : Nat) : Prop :=
  (∃ s, At ts i (.backend x) s) ∧ j = i+1

/-- The optional separator belongs to the file but lies outside the declaration span. -/
def DeclRange (ts : Array Token) (i j k : Nat) (s : Span) : Prop :=
  Covers ts i j s ∧ (k = j ∨ Separator ts ";;" j k)

/-- One declaration and at most one following separator. The module body's
ordered sequence is nonempty and ends immediately before its matching end. -/
inductive ModuleItem (ts : Array Token) : Nat → Decl → Nat → Prop where
  | spec {i j k l m s x ascii t} : SymbolAt ts i "val" → NameSyntax ts (i+1) x j →
      AsciiSyntax ts j ascii k → SymbolAt ts k ":" → TypeSyntax ts .ty (k+1) t l →
      DeclRange ts i l m s → ModuleItem ts i ⟨s,.spec x ascii ⟨none,t⟩⟩ m
  | alias {i j k l s x p} : SymbolAt ts i "module" → NameSyntax ts (i+1) x j →
      x.val.toList.head?.any Char.isUpper = true → SymbolAt ts j "=" →
      PathSyntax ts (j+1) p k → DeclRange ts i k l s → ModuleItem ts i ⟨s,.moduleAlias x p⟩ l
  | body {i j k l s x ds} : SymbolAt ts i "module" → NameSyntax ts (i+1) x j →
      x.val.toList.head?.any Char.isUpper = true → SymbolAt ts j "=" →
      SymbolAt ts (j+1) "struct" → ds ≠ [] → Series Eq (ModuleItem ts) (j+2) ds k →
      SymbolAt ts k "end" → DeclRange ts i (k+1) l s → ModuleItem ts i ⟨s,.moduleDef x ds⟩ l
  | paths {i j k l s act ps} : ActionSyntax ts i act j → ps ≠ [] →
      Series Eq (PathSyntax ts) j ps k → DeclRange ts i k l s →
      ModuleItem ts i ⟨s,.modules act ps⟩ l
  | backends {i j k l s act xs} : ActionSyntax ts i act j → xs ≠ [] →
      Series Eq (BackendSyntax ts) j xs k → DeclRange ts i k l s →
      ModuleItem ts i ⟨s,.backendModules act .all xs⟩ l

end Silmaril.Logic.Lem.Surface.Parser
