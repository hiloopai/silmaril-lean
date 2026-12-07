module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSource

@[expose] public section

/-! # Balanced flat token runs for the WAT reader's structured instructions

Production `Source.controlFuel?` finds a block's body with `Source.splitControl`, which scans a
flat token run for the first `end` (or `else`) at nesting depth `0`. `Balanced xs` says that `xs`
is a run that scan passes over whole. It is built from:
* any token that is not one of the control atoms `block`, `loop`, `if`, `try_table`, `end` and
  `else`;
* nested groups `block … end` and `loop … end` around a balanced run.

Flat body text that Wax prints for straight-line instructions and nested value blocks is balanced.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Formats.SExpEncoding

/-- The control atoms that `Source.splitControl` reacts to. -/
def controlAtom (x : SExp) : Bool :=
  x == .atom (.sym "block") || x == .atom (.sym "loop") || x == .atom (.sym "if") ||
    x == .atom (.sym "try_table") || x == .atom (.sym "end") || x == .atom (.sym "else")

/-- A flat token run with balanced `block`/`loop` … `end` groups. -/
inductive Balanced : List SExp → Prop where
  | nil : Balanced []
  | tok {x : SExp} {xs : List SExp} (hx : controlAtom x = false) (h : Balanced xs) :
      Balanced (x :: xs)
  | group {kw : String} {inner xs : List SExp} (hkw : kw = "block" ∨ kw = "loop")
      (hi : Balanced inner) (h : Balanced xs) :
      Balanced (.atom (.sym kw) :: inner ++ .atom (.sym "end") :: xs)

end Silmaril.Wasm.Wax.Full.Decompile.Param
