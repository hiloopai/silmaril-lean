module

public import Silmaril.Logic.Lem.Surface.Parser.Modules.Defs
public import Silmaril.Logic.Lem.Surface.Parser.TypeGroups.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Defs

/-! # Lem target restrictions and declaration directives -/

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

def componentWord : Component → String
  | .function => "function" | .field => "field" | .ty => "type" | .mod => "module"

/-- The reference converts a decimal precedence to a machine integer. -/
def PriorityAt (ts : Array Token) (i : Nat) (n : Nat) : Prop :=
  (∃ text s, At ts i (.literal (.num text n)) s ∧ text.toList.all Char.isDigit = true) ∧ n ≤ maxOCamlInt

inductive FixitySyntax (ts : Array Token) : Nat → Fixity → Nat → Prop where
  | default {i} : FixitySyntax ts i .default i
  | left {i n} : SymbolAt ts i "left_assoc" → PriorityAt ts (i+1) n → FixitySyntax ts i (.left n) (i+2)
  | right {i n} : SymbolAt ts i "right_assoc" → PriorityAt ts (i+1) n → FixitySyntax ts i (.right n) (i+2)
  | nonAssoc {i n} : SymbolAt ts i "non_assoc" → PriorityAt ts (i+1) n → FixitySyntax ts i (.nonAssoc n) (i+2)

def RawStringAt (ts : Array Token) (i : Nat) (raw : String) : Prop :=
  ∃ d s, At ts i (.literal (.str raw d)) s

/-- A following `let` starts a replacement expression. To leave the
representation undefined before a value declaration, insert `;;`. -/
inductive TermRepSyntax (ts : Array Token) : Nat → TermRep → Nat → Prop where
  | undefined {i} : ¬ SymbolAt ts i "let" → TermRepSyntax ts i .undefined i
  | replacement {i j e} : ExprSyntax ts .full i e j → TermRepSyntax ts i (.replacement e) j
  | operator {i j k f s} : SymbolAt ts i "infix" → FixitySyntax ts (i+1) f j →
      BackendSyntax ts j s k → TermRepSyntax ts i (.operator f s) k
  | special {i j s xs} : SymbolAt ts i "special" → RawStringAt ts (i+1) s →
      Series Eq (ExprSyntax ts .field) (i+2) xs j → TermRepSyntax ts i (.special s xs) j

inductive SortSyntax (ts : Array Token) : Nat → Option String → Nat → Prop where
  | wild {i} : SymbolAt ts i "_" → SortSyntax ts i none (i+1)
  | named {i j s} : BackendSyntax ts i s j → SortSyntax ts i (some s) j

/-- The parameters of a term representation are plain name tokens. -/
def RepParam (ts : Array Token) (i : Nat) (x : Name) (j : Nat) : Prop :=
  At ts i (.name x.val) x.span ∧ j = i+1

inductive OptionalPath (ts : Array Token) : Nat → Option Path → Nat → Prop where
  | none {i} : OptionalPath ts i none i
  | some {i j p} : PathSyntax ts i p j → OptionalPath ts i (some p) j

inductive TargetDirective (ts : Array Token) (t : Target) : Nat → Directive → Nat → Prop where
  | sorts {i j k p xs} : SymbolAt ts i "target_sorts" → PathSyntax ts (i+1) p j → SymbolAt ts j "=" →
      Series Eq (SortSyntax ts) (j+1) xs k → TargetDirective ts t i (.sorts t p xs) k
  | typeRep {i j k l p ps x} : SymbolAt ts i "target_rep" → SymbolAt ts (i+1) "type" →
      PathSyntax ts (i+2) p j → Series Eq (ParamSyntax ts) j ps k → SymbolAt ts k "=" →
      TypeSyntax ts .ty (k+1) x l → TargetDirective ts t i (.typeRep t p ps x) l
  | termRep {i j k l p ps x} {fn : Bool} : SymbolAt ts i "target_rep" →
      SymbolAt ts (i+1) (if fn then "function" else "field") → PathSyntax ts (i+2) p j →
      Series Eq (RepParam ts) j ps k → SymbolAt ts k "=" → TermRepSyntax ts (k+1) x l →
      TargetDirective ts t i (.termRep t (if fn then .function else .field) p ps x) l

inductive FilteredDirective (ts : Array Token) (f : Targets) : Nat → Directive → Nat → Prop where
  | currentModule {i j x} : SymbolAt ts i "rename" → SymbolAt ts (i+1) "module" → SymbolAt ts (i+2) "=" →
      NameSyntax ts (i+3) x j → FilteredDirective ts f i (.renameModule f x) j
  | rename {i j k c p x} : SymbolAt ts i "rename" → SymbolAt ts (i+1) (componentWord c) →
      PathSyntax ts (i+2) p j → SymbolAt ts j "=" → NameSyntax ts (j+1) x k →
      FilteredDirective ts f i (.rename f c p x) k
  | ascii {i j k c p s} : SymbolAt ts i "ascii_rep" → SymbolAt ts (i+1) (componentWord c) →
      PathSyntax ts (i+2) p j → SymbolAt ts j "=" → BackendSyntax ts (j+1) s k →
      FilteredDirective ts f i (.asciiRep f c p s) k
  | message {i j p s} : SymbolAt ts i "compile_message" → PathSyntax ts (i+1) p j → SymbolAt ts j "=" →
      RawStringAt ts (j+1) s → FilteredDirective ts f i (.compileMessage f p s) (j+2)
  | termination {i j p} {b : Bool} : SymbolAt ts i "termination_argument" → PathSyntax ts (i+1) p j →
      SymbolAt ts j "=" → SymbolAt ts (j+1) (if b then "automatic" else "manual") →
      FilteredDirective ts f i (.termination f p b) (j+2)
  | patterns {i j k l m p ps cs e} {b : Bool} : SymbolAt ts i "pattern_match" →
      SymbolAt ts (i+1) (if b then "exhaustive" else "inexhaustive") → PathSyntax ts (i+2) p j →
      Series Eq (ParamSyntax ts) j ps k → SymbolAt ts k "=" → SymbolAt ts (k+1) "[" →
      Semis ts (PathSyntax ts) (k+2) cs l → SymbolAt ts l "]" → OptionalPath ts (l+1) e m →
      FilteredDirective ts f i (.patternMatch f b p ps cs e) m

inductive DirectiveSyntax (ts : Array Token) : Nat → Directive → Nat → Prop where
  | flag {i j k x y} : SymbolAt ts i "set_flag" → NameSyntax ts (i+1) x j →
      SymbolAt ts j "=" → NameSyntax ts (j+1) y k → DirectiveSyntax ts i (.flag x y) k
  | single {i j k t d} : TargetSyntax ts i t j → TargetDirective ts t j d k → DirectiveSyntax ts i d k
  | filtered {i j k f d} : TargetsSyntax ts i f j → FilteredDirective ts f j d k → DirectiveSyntax ts i d k

def DirectiveEnd (ts : Array Token) (j : Nat) : Prop :=
  TypeEnd ts j ∧ ExprEnd ts j ∧ Delimited ts j ["infix","special","forall","exists","if","fun"]

end Silmaril.Logic.Lem.Surface.Parser
