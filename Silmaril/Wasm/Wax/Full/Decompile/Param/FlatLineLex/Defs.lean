module

public import Silmaril.Wasm.Wax.Full.Compile.Wat.Render.Defs
public import Silmaril.Formats.SExp.EncodingWatDefs
public import Silmaril.Formats.SExp.EncodingWatExec

@[expose] public section

/-! # Flat, single-line instruction words of Wax's native WAT printer

Wax's printer `Wat.renderModule` lays out each body instruction with `Wat.instrLines d i`. For a
non-structured instruction that is `Wat.fillLines d (Wat.items (Wat.plain i))`: it splits the
`plain` text into items at spaces outside groups, then fills them greedily into lines of width
`Wat.margin` starting at column `2 * d`.

* `PlainWord w`: a nonempty word of WAT identifier characters (`IsIdChar`). These contain no space,
  quote, parenthesis or semicolon, so `items` never splits inside one and the lexer reads it as one
  token.
* `flatText ws`: the words joined by single spaces.
* `FlatAt d i ws`: the instruction is non-structured, its `plain` text is `flatText ws` of
  `PlainWord`s, and that text fits the margin **at its actual indentation** `2 * d`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

/-- A nonempty word of WAT identifier characters. -/
def PlainWord (w : String) : Prop := w.toList ≠ [] ∧ ∀ c ∈ w.toList, IsIdChar c

/-- Words joined by single spaces. -/
instance : DecidablePred PlainWord := fun w => by unfold PlainWord; infer_instance

def flatText : List String → String
  | [] => ""
  | [w] => w
  | w :: ws => w ++ " " ++ flatText ws

/-- A flat, single-line instruction at depth `d` with words `ws`. -/
structure FlatAt (d : Nat) (i : Target.TInstr) (ws : List String) : Prop where
  /-- `instrLines` takes the non-structured path: fill the items of the `plain` text. -/
  shape : Wat.instrLines d i = (do pure (Wat.fillLines d (Wat.items (← Wat.plain i))))
  /-- The `plain` text is the words joined by single spaces. -/
  plain : Wat.plain i = .ok (flatText ws)
  /-- At least one word. -/
  ne : ws ≠ []
  /-- Every word is a `PlainWord`. -/
  words : ∀ w ∈ ws, PlainWord w
  /-- The line fits the margin at its indentation. -/
  width : 2 * d + (flatText ws).length ≤ Wat.margin

/-- The atoms the production lexer assigns to the words of a flat body. -/
def flatAtoms (words : Target.TInstr → List String) (is : List Target.TInstr) : List SExp :=
  is.flatMap fun i => (words i).map fun w => .atom (classify w.toList)

/-- The words of the straight-line instructions the operator-tree and constant-tree bodies use:
`local.get x`, an integer `t.const`, and a binary operator. Other instructions get no words, so
`FlatAt` (which requires words) does not hold for them. -/
def straightWords : Target.TInstr → List String
  | .localGet x => ["local.get", Wat.idx x]
  | .const (.i32 s) => ["i32.const", s]
  | .const (.i64 s) => ["i64.const", s]
  | .binOp op => [Wat.binOp op]
  | _ => []

end Silmaril.Wasm.Wax.Full.Decompile.Param
