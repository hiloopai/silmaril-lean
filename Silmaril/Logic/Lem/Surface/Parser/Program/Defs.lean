module

public import Silmaril.Logic.Lem.Surface.Parser.Modules.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Relations.Defs

/-! # Lem declarations and mixed files -/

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

inductive MethodSyntax (ts : Array Token) : Nat → Method → Nat → Prop where
  | method {i j k l m f x a t} : SymbolAt ts i "val" → TargetsSyntax ts (i+1) f j → NameSyntax ts j x k →
      AsciiSyntax ts k a l → SymbolAt ts l ":" → TypeSyntax ts .ty (l+1) t m → MethodSyntax ts i ⟨f,x,a,t⟩ m

inductive InlineSyntax (ts : Array Token) : Nat → Bool → Nat → Prop where
  | plain {i} : InlineSyntax ts i false i
  | inline {i} : SymbolAt ts i "inline" → InlineSyntax ts i true (i+1)

def instanceWord (isDefault : Bool) : String := if isDefault then "default_instance" else "instance"

inductive ClassBlock (ts : Array Token) : Nat → DeclNode → Nat → Prop where
  | cls {i j k l m b x p ms} : SymbolAt ts i "class" → InlineSyntax ts (i+1) b j → SymbolAt ts j "(" →
      NameSyntax ts (j+1) x k → ParamSyntax ts k p l → SymbolAt ts l ")" → ms ≠ [] →
      Series Eq (MethodSyntax ts) (l+1) ms m → SymbolAt ts m "end" →
      ClassBlock ts i (.classDef b x p ms) (m+1)
  | inst {i j k l m b q c t vs} : SymbolAt ts i (instanceWord b) → QuantSyntax ts true (i+1) q j →
      SymbolAt ts j "(" → PathSyntax ts (j+1) c k → InstanceArgSyntax ts k t l → SymbolAt ts l ")" →
      vs ≠ [] → Series Eq (ValueSyntax ts) (l+1) vs m → SymbolAt ts m "end" →
      ClassBlock ts i (.instanceDef b q c t vs) (m+1)

def claimWord : ClaimKind → String
  | .lemma => "lemma" | .theorem => "theorem" | .assertion => "assert"

/-- Mix declaration forms at any depth of module nesting. The old module productions remain usable without conversion. -/
inductive ProgramItem (ts : Array Token) : Nat → Decl → Nat → Prop where
  | moduleItem {i d j} : ModuleItem ts i d j → ProgramItem ts i d j
  | spec {i j k l m s x a t} : SymbolAt ts i "val" → NameSyntax ts (i+1) x j → AsciiSyntax ts j a k →
      SymbolAt ts k ":" → SchemeSyntax ts (k+1) t l → DeclRange ts i l m s → ProgramItem ts i ⟨s,.spec x a t⟩ m
  | relations {i j k l m s f rs cs} : SymbolAt ts i "indreln" → TargetsSyntax ts (i+1) f j →
      Separated ts "and" (RelationSyntax ts) j rs k → Separated ts "and" (RuleSyntax ts) k cs l →
      DeclRange ts i l m s → ProgramItem ts i ⟨s,.relations f rs cs⟩ m
  | classItem {i j k s d} : ClassBlock ts i d j → DeclRange ts i j k s → ProgramItem ts i ⟨s,d⟩ k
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
  | spec {x a t} : ProgramDecl (.spec x a t)
  | relations {f rs cs} : ProgramDecl (.relations f rs cs)
  | classDef {b x p ms} : ProgramDecl (.classDef b x p ms)
  | instanceDef {b q p t vs} : ProgramDecl (.instanceDef b q p t vs)
  | alias {x p} : ProgramDecl (.moduleAlias x p)
  | paths {act ps} : ProgramDecl (.modules act ps)
  | backends {act f xs} : ProgramDecl (.backendModules act f xs)
  | body {x ds} : (∀ d ∈ ds, ProgramDecl d.val) → ProgramDecl (.moduleDef x ds)

end Silmaril.Logic.Lem.Surface.Parser
