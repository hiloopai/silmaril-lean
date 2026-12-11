module
public import Silmaril.Logic.Lem.Surface.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Program.Defs
public import Silmaril.Logic.Lem.Surface.Lexer.Grammar.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Table
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Equality

/-! # Derivations of the numbered Lem grammar

A witness describes a forest in source order. It carries no payload,
location, symbol names, or proposed AST. Production numbers start at 1.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface.Parser.Certificate
open Lexer

def rule? (g : Array Production) : Nat → Option Production
  | 0 => none
  | n+1 => g[n]?

/-- Only nonempty reductions need locations. -/
def extent (ts : Array Token) (i j : Nat) : Span :=
  if i < j then
    ⟨(ts[i]?.getD default).span.start, (ts[j-1]?.getD default).span.stop⟩
  else default

def applyAction : Nat → Action
  | 0 => fun _ _ => none
  | n+1 => fun s args => table[n]?.bind fun r => r.2 s args

/-- Derive a sequence of symbols over a contiguous interval of the original
tokens, synthesizing one semantic value per symbol. -/
inductive Builds (g : Array Production) (ts : Array Token) :
    List String → Nat → List Value → Nat → Prop where
  | nil {i} : Builds g ts [] i [] i
  | shift {sym syms i t vs j} : ts[i]? = some t → tag t.kind = some sym →
      Builds g ts syms (i+1) vs j → Builds g ts (sym :: syms) i (.tok t :: vs) j
  | reduce {n lhs rhs syms i args j v vs k} : rule? g n = some (lhs, rhs) →
      Builds g ts rhs i args j → applyAction n (extent ts i j) args = some v →
      Builds g ts syms j vs k → Builds g ts (lhs :: syms) i (v :: vs) k

/-- Leftmost rewriting with terminal consumption. Independent of both
Surface values and the semantic actions. -/
inductive Generates (g : Array Production) (ts : Array Token) :
    List String → Nat → Nat → Prop where
  | nil {i} : Generates g ts [] i i
  | token {sym syms i t j} : ts[i]? = some t → tag t.kind = some sym →
      Generates g ts syms (i+1) j → Generates g ts (sym :: syms) i j
  | expand {n lhs rhs syms i j} : rule? g n = some (lhs, rhs) →
      Generates g ts (rhs ++ syms) i j → Generates g ts (lhs :: syms) i j

/-- Character partition, ordinary selection constraints and numbered
construction of the same located tree. The input pair is filename and
source, in the linker's order. Neither parser nor replay occurs here. -/
def Selected (g : Array Production) (src : String × String) (f : File) : Prop :=
  f.filename = src.1 ∧ f.source = src.2 ∧ f.decls ≠ [] ∧
    ∃ ts : Array Token, ScanSyntax {file := src.1} .adjacent src.2.toList (.ok ts.toList) ∧
      Series Eq (ProgramItem ts) 0 f.decls (ts.size-1) ∧
      Builds g ts ["file"] 0 [.decls f.decls] ts.size

def lengthSymbol : LengthLevel → String
  | .atom => "atomic_nexp" | .product => "star_nexp" | .sum => "nexp"

def patternSymbol : PatternLevel → String
  | .atom => "atomic_pat" | .app => "app_pat" | .pat => "pat"

def typeSymbol : TypeLevel → String
  | .atom => "atomic_typ" | .arg => "appt_typ" | .app => "app_typ"
  | .product => "star_typ" | .ty => "typ"

/-- A numbered definition, its original range and optional separator. -/
def Item (ts : Array Token) (i : Nat) (d : Decl) (k : Nat) : Prop :=
  ∃ j, Builds grammar ts ["def"] i [.decl d] j ∧ DeclRange ts i j k d.span

inductive Witness where
  | nil
  | shift (rest : Witness)
  | reduce (n : Nat) (children rest : Witness)

/-- Structural recursion on the witness, with no search, backtracking or fuel. -/
def replay (ts : Array Token) : Witness → List String → Nat → Option (List Value × Nat)
  | .nil, [], i => some ([], i)
  | .shift rest, sym :: syms, i => do
    let t ← ts[i]?
    if tag t.kind ≠ some sym then none else
      let (vs, j) ← replay ts rest syms (i+1)
      return (.tok t :: vs, j)
  | .reduce n kids rest, sym :: syms, i => do
    let (lhs, rhs) ← rule? grammar n
    if lhs ≠ sym then none else
      let (args, j) ← replay ts kids rhs i
      let v ← applyAction n (extent ts i j) args
      let (vs, k) ← replay ts rest syms j
      return (v :: vs, k)
  | _, _, _ => none

/-- File success requires the final Eof shift as well. -/
def reconstruct (ts : Array Token) (w : Witness) : Option (List Decl) :=
  match replay ts w ["file"] 0 with
  | some ([.decls ds], j) => if j = ts.size then some ds else none
  | _ => none

/-- Compare the original tree, including every source position. -/
def check (w : Witness) (f : File) : Bool :=
  match tokenize f.filename f.source with
  | .ok ts => decide (reconstruct ts w = some f.decls)
  | .error _ => false

/-- Return the ordinary parser's result only after certification. -/
def parse (filename source : String) (w : Witness) : Option File :=
  match parseFileNamed filename source with
  | .ok f => if check w f then some f else none
  | .error _ => none

/-- Decode a postorder sequence of shifts (0) and reductions (1–376).
The decoder is untrusted. All shape, action and token checks are in replay. -/
def decode (steps : List Nat) : Option Witness := do
  let mut stack : List (Witness → Witness) := []
  for n in steps do
    if n = 0 then stack := Witness.shift :: stack
    else
      let (_, rhs) ← rule? grammar n
      let mut kids := Witness.nil
      for _ in rhs do
        let fn :: tail := stack | none
        kids := fn kids
        stack := tail
      stack := Witness.reduce n kids :: stack
  let [root] := stack | none
  return root .nil

end Silmaril.Logic.Lem.Surface.Parser.Certificate
