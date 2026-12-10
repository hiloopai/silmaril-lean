module

public import Silmaril.Calculi.Forsp.Reference
public import Silmaril.Calculi.ForspSyntax.Forth

/-!
# Evaluating Forsp text

The first expanded object is the computation. Subsequent objects are input
for `read`. Syntax errors and an empty stream are reported by the reader.
Improper code, missing quote operands and primitive faults are core results.
-/

@[expose] public section

namespace Silmaril.Calculi.ForspSyntax

open Forsp

variable {S D P R : Type}

/-- Parse the whole stream eagerly. No check of quote arity is performed here. -/
def evalFile (r : Reader) (a : Alphabet S D)
    (eval : Obj S D P → List (Obj S D P) → R) (text : String) : Except ReadError R :=
  match readText r a text with
  | .error e => .error e
  | .ok [] => .error .emptyProgram
  | .ok (body :: input) => .ok (eval body input)

abbrev FileResult := ListResult String Int64 Reference.Prim Reference.World

/-- Use the core's reference initialization, primitive handler and allocation. -/
def runFile (fuel : Nat) (text : String) (macros : Macros := .full) :
    Except ReadError FileResult :=
  evalFile { macros } reference (fun body input => Reference.run fuel body input) text

/-- Same core profile with numeric interpretation deferred to instruction lookup. -/
def Forth.runNumbers (fuel : Nat) (text : String) (macros : Macros := .full) :
    Except ReadError FileResult :=
  evalFile { macros } (words Int64) (fun body input =>
    Forth.run Forth.numbers Reference.rules Reference.handler fuel (Reference.start body input)) text

/-- The two binding primitives suffice to exercise the alternative alphabets. -/
inductive Binding where
  | push | pop
  deriving Repr, DecidableEq

def Binding.leaf (b : Binding) (key : String) : Leaf :=
  .scalar (match b with | .push => .push | .pop => .pop) key

def Binding.name : Binding → String
  | .push => "push"
  | .pop => "pop"

def Binding.env (name : String → S) : Env S D Binding :=
  [(name Binding.pop.name, .prim .pop), (name Binding.push.name, .prim .push)]

def Binding.handler [DecidableEq S] : ListHandler S D Binding Unit
  | .push => pushName
  | .pop => popName

/-- With no data constructors, numerals can still be recognized on a miss.
Only binding primitives are installed, so trailing input is unused. -/
def Forth.runStrings (fuel : Nat) (text : String) (macros : Macros := .full) :
    Except ReadError (ListResult String Empty Binding Unit) :=
  evalFile { macros } (words Empty) (fun body _ =>
    Forth.run Forth.strings { quote := "quote" } Binding.handler fuel
      (.start body (Binding.env id) [] ())) text

/-- Symbols, strings and numbers with either a reserved name or a separate
quote instruction. Only binding primitives are installed. -/
def runTyped (mode : QuoteMode) (fuel : Nat) (text : String) (macros : Macros := .full) :
    Except ReadError (ListResult Name Literal Binding Unit) :=
  evalFile { macros, strings := true } (typed mode) (fun body _ =>
    Forsp.run { quote := .quote } Binding.handler fuel
      (.start body (Binding.env Name.word) [] ())) text

end Silmaril.Calculi.ForspSyntax
