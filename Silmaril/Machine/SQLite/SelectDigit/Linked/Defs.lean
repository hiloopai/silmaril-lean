module

public import Silmaril.Machine.SQLite.SelectDigit.Defs
public import Silmaril.Semantics.FunctionBag.Defs
public import Silmaril.Formats.Grammar.Prefix.Contract.Defs
public import Silmaril.Logic.Hoare.Implementation.Selection

/-! # A caller and provider in separate owners of a function bag

This is a logical import/export interface. The only calling convention
passes a byte list and returns an optional number and remainder.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.SelectDigit.Linked

open Semantics.FunctionBag Formats.Grammar.Prefix

def slot : Key → FunctionId
  | .digit => ⟨1, 0⟩
  | .statement => ⟨0, 0⟩

def binding : Binding Unit Unit where
  required := ⟨⟨"digit", (slot .statement, 0), some (slot .digit)⟩, "digit", (), []⟩
  offered := ⟨⟨"digit", slot .digit, none⟩, "digit", (), []⟩

def shape : Shape Unit Unit where
  members := [slot .statement, slot .digit]
  imports := [binding.required]
  exports := [⟨⟨"statement", slot .statement, none⟩, "statement", (), []⟩, binding.offered]
  wires := []
  effects := []

/-- No machine addresses or extra visibility restrictions in this example. -/
def policy : LinkPolicy Unit Unit Unit := ⟨fun _ => True, fun _ _ => True⟩

def linked : LinkWitness shape policy :=
  ⟨[binding], (), by decide +kernel, fun _ _ => trivial, trivial⟩

def unlinked : LinkWitness shape policy :=
  ⟨[], (), by decide +kernel, fun _ _ => trivial, trivial⟩

/-- Each body is a function of the provider. The caller is callable only
once its import has been bound to that provider. -/
def bag : Bag shape (Parser Nat → Parser Nat) Unit where
  body f := if f.val = slot .digit then id else statement
  residual := []

/-- Missing slots and unresolved dependencies fail selection. The selected
parser can independently return `none` on malformed input. -/
def lookup (w : LinkWitness shape policy) (p : Parser Nat) (f : FunctionId) :
    Option (Parser Nat) :=
  if h : f ∈ shape.members then
    if f = slot .digit ∨ (w.resolve "digit").map (·.offered.cut.target) = some (slot .digit) then
      some ((w.flattenBag bag).body ⟨f, h⟩ p)
    else none
  else none

open Logic.Hoare
open Formats.Tokenization (Bytes)
open Implementation (Selection)

abbrev evaluator := Bundle.functions Bytes (Contract.Reply Nat)

abbrev logic (w : LinkWitness shape policy) (p : Parser Nat) :=
  (Selection.plain (lookup w p)).logic (Bundle.optional evaluator).logic

abbrev goals (w : LinkWitness shape policy) (p : Parser Nat) :=
  Bundle.calls (logic w p) slot (fun _ => Set.univ)
    (fun k => Contract.agrees (Spec.ofPrefix (grammar k)))

end Silmaril.Machine.SQLite.SelectDigit.Linked
