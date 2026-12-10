module

public import Silmaril.Logic.Lem.Surface.Parser.Modules.Defs
public import Silmaril.Logic.Lem.Surface.Parser.TypeGroups.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Defs

/-! # Lem files containing modules, unquantified specifications, type definitions, values and claims -/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

def targetWord : Target → String
  | .hol => "hol" | .ocaml => "ocaml" | .coq => "coq" | .isabelle => "isabelle"
  | .tex => "tex" | .html => "html" | .lem => "lem"

def TargetSyntax (ts : Array Token) (i : Nat) (t : Target) (j : Nat) : Prop :=
  (∃ s, At ts i (.name (targetWord t)) s) ∧ j = i+1

inductive TargetsSyntax (ts : Array Token) : Nat → Targets → Nat → Prop where
  | all {i} : TargetsSyntax ts i .all i
  | nonExec {i} : SymbolAt ts i "non_exec" → TargetsSyntax ts i .nonExec (i+1)
  | empty {i} : SymbolAt ts i "{" → SymbolAt ts (i+1) "}" → TargetsSyntax ts i (.only []) (i+2)
  | only {i j xs} : SymbolAt ts i "{" → Separated ts ";" (TargetSyntax ts) (i+1) xs j →
      SymbolAt ts j "}" → TargetsSyntax ts i (.only xs) (j+1)
  | except {i j xs} : SymbolAt ts i "~{" → Separated ts ";" (TargetSyntax ts) (i+1) xs j →
      SymbolAt ts j "}" → TargetsSyntax ts i (.except xs) (j+1)

abbrev ClauseSyntax (ts : Array Token) := BindingSyntax ts (ExprSyntax ts .full)

inductive ValueSyntax (ts : Array Token) : Nat → ValueDef → Nat → Prop where
  | plain {i j k f b} : SymbolAt ts i "let" → TargetsSyntax ts (i+1) f j →
      ClauseSyntax ts false j b k → ValueSyntax ts i (.plain f b) k
  | inline {i j k f b} : SymbolAt ts i "let" → SymbolAt ts (i+1) "inline" →
      TargetsSyntax ts (i+2) f j → ClauseSyntax ts false j b k → ValueSyntax ts i (.inline f b) k
  | transform {i j k f b} : SymbolAt ts i "let" → SymbolAt ts (i+1) "lem_transform" →
      TargetsSyntax ts (i+2) f j → ClauseSyntax ts false j b k → ValueSyntax ts i (.transform f b) k
  | recursive {i j k f bs} : SymbolAt ts i "let" → SymbolAt ts (i+1) "rec" →
      TargetsSyntax ts (i+2) f j → Separated ts "and" (ClauseSyntax ts true) j bs k →
      ValueSyntax ts i (.recursive f bs) k

def claimWord : ClaimKind → String
  | .lemma => "lemma" | .theorem => "theorem" | .assertion => "assert"

/-- Extend module files with type, value and claim declarations, including inside
nested modules. The old module productions remain usable without conversion. -/
inductive ProgramItem (ts : Array Token) : Nat → Decl → Nat → Prop where
  | moduleItem {i d j} : ModuleItem ts i d j → ProgramItem ts i d j
  | types {i j k s ds} : SymbolAt ts i "type" → Separated ts "and" (TypeDefSyntax ts) (i+1) ds j →
      DeclRange ts i j k s → ProgramItem ts i ⟨s,.types ds⟩ k
  | value {i j k s v} : ValueSyntax ts i v j → DeclRange ts i j k s → ProgramItem ts i ⟨s,.value v⟩ k
  | claim {i j k l m s c f x e} : SymbolAt ts i (claimWord c) → TargetsSyntax ts (i+1) f j →
      NameSyntax ts j x k → SymbolAt ts k ":" → ExprSyntax ts .full (k+1) e l →
      DeclRange ts i l m s → ProgramItem ts i ⟨s,.claim c f x e⟩ m
  | backends {i j k l m s act f xs} : ActionSyntax ts i act j → TargetsSyntax ts j f k →
      xs ≠ [] → Series Eq (BackendSyntax ts) k xs l → DeclRange ts i l m s →
      ProgramItem ts i ⟨s,.backendModules act f xs⟩ m
  | body {i j k l s x ds} : SymbolAt ts i "module" → NameSyntax ts (i+1) x j →
      x.val.toList.head?.any Char.isUpper = true → SymbolAt ts j "=" →
      SymbolAt ts (j+1) "struct" → ds ≠ [] → Series Eq (ProgramItem ts) (j+2) ds k →
      SymbolAt ts k "end" → DeclRange ts i (k+1) l s → ProgramItem ts i ⟨s,.moduleDef x ds⟩ l

/-- Constructor restriction on candidate files. It imposes no conditions on
expression, pattern, type or target payloads, names, spans or source tokens. -/
inductive ProgramDecl : DeclNode → Prop where
  | types {ds} : ProgramDecl (.types ds)
  | value {v} : ProgramDecl (.value v)
  | claim {c f x e} : ProgramDecl (.claim c f x e)
  | spec {x a t} : ProgramDecl (.spec x a ⟨none,t⟩)
  | alias {x p} : ProgramDecl (.moduleAlias x p)
  | paths {act ps} : ProgramDecl (.modules act ps)
  | backends {act f xs} : ProgramDecl (.backendModules act f xs)
  | body {x ds} : (∀ d ∈ ds, ProgramDecl d.val) → ProgramDecl (.moduleDef x ds)

end Silmaril.Logic.Lem.Surface.Parser
