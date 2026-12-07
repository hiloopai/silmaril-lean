module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DWatLayout.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDWatLayout

/-! # Wax's native `.plain` layout of the declared-local model

This is the first step of the declared-local text read-back (`DWatText`, #8720). It is a printer
fact only: no lexing, parsing or read-back claim.

**`fill` only regroups** (`fill_chunks`). Production `Wat.fill col xs` is greedy, with margin
`78`. When every item is non-empty and fits at column `col`, it returns the `" "`-joined chunks
of a regrouping of `xs`: non-empty chunks whose concatenation is `xs`. Lines break only between
items, never inside one.

**The layout** (`renderModule_dLowered`). For every `DFn`, with no further premise, Wax's native
printer succeeds on `dLowered f`. Its output is `dWatText f chunks` for some chunking `chunks` of
the local items `dLocalItems f`:
* the type field's lines;
* the head and signature lines;
* one line per chunk of `(local $x_k T)` items;
* one flat line per body instruction;
* `)`.

The chunking is left existential because `fill`'s breaks depend on the digit widths of `$x_k`.
The pre-layout passes (`expandChecked`, `declareRefs`, `Aliases.expand`) leave `dLowered f`
unchanged. Every body instruction is a flat line: the trees' `local.get $x_0`/`$x_1` and binary
operators, `local.set $x_k` and `local.get $x_r`, with names below `10 ^ 20` of at most 23
characters.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **`fill` regroups its items** when each is non-empty and fits at `col`. -/
theorem fill_chunks (col : Nat) (xs : List String)
    (h : ∀ y ∈ xs, y ≠ "" ∧ col + y.length ≤ Wat.margin) :
    ∃ chunks : List (List String), Wat.fill col xs = chunks.map (" ".intercalate ·) ∧
      chunks.flatten = xs ∧ ∀ ch ∈ chunks, ch ≠ [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DWatLayout.fill_chunks col xs h

/-- **The layout** of the declared-local model, by chunks of its local items. -/
theorem renderModule_dLowered (f : DFn) :
    ∃ chunks : List (List String), chunks.flatten = dLocalItems f ∧
      (∀ ch ∈ chunks, ch ≠ []) ∧
      Wat.renderModule .plain (dLowered f) = .ok (dWatText f chunks) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DWatLayout.renderModule_dLowered f

end Silmaril.Wasm.Wax.Full.Decompile.Param
