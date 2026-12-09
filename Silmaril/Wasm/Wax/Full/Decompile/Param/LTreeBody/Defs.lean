module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwSetElab.Defs

@[expose] public section

/-! # A declared-local body with `LTree` writes: the write statement and the typed body

`LTree.SetLocal k e j`: `j` is the write `x_k = v`, with `v` shaped as the `LTree` `e`, and no
hints. It is `OpTree.SetLocal` with an `LTree` value. `LTree.typedSetAt e j c` is the typed write
the elaborator builds, with the value's cells numbered from `c`.

`ltTypedSets ws js c` lists the typed writes for statements `js` written as `ws` (target index,
value tree). `ltLeaves ws` is the number of cells their values take. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- `j` is `x_k = v` with `v` shaped as `e`, and no hints. -/
def LTree.SetLocal {m : Nat} (k : Nat) (e : LTree m) (j : Instr Loc) : Prop :=
  ∃ x v info hints, j = .mk (.set x none v) info hints ∧ x.desc = Convert.localName k ∧
    e.Shaped v ∧ Lower.Hints.isEmpty hints = true ∧ e.NoHints v

/-- The typed write for a `set` statement whose value is shaped as `e`. -/
def LTree.typedSetAt {m : Nat} (e : LTree m) : Instr Loc → Nat → TypedInstr
  | .mk (.set x op v) info hints, c => .mk (.set x op (e.typedAt v c)) (annot #[] info) hints
  | _, _ => .mk .nop (annot #[] Loc.dummy) {}

/-- The typed writes, cells numbered from `c` in statement order. -/
def ltTypedSets {m : Nat} : List (Nat × LTree m) → List (Instr Loc) → Nat → List TypedInstr
  | w :: ws, j :: js, c => w.2.typedSetAt j c :: ltTypedSets ws js (c + w.2.leaves)
  | _, _, _ => []

/-- The number of cells the writes' values take. -/
def ltLeaves {m : Nat} (ws : List (Nat × LTree m)) : Nat := (ws.map (·.2.leaves)).sum

end Silmaril.Wasm.Wax.Full.Decompile.Param
