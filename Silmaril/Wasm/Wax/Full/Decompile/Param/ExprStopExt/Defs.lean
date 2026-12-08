module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExprLoop

/-! # A widened expression stop predicate

`Stops p u` (`OpTreeParse.Defs`) lists the tokens that end an expression parsed at minimum level
`p`: `;`, `)`, `]`, `}`, `,`, or a binary operator below `p`. Production `exprTail` also stops, at
every level, at the block delimiters `=>`, `{` and `else`, which follow an `if` condition and a
`while` condition, and close an `if` branch. `StopsExt` adds exactly those three tokens. The
parser is unchanged; this is only a name for a set of tokens it already stops at.

`ChainOkExt` is `ExprLoop.ChainOk` (the operator loop's item condition) with `StopsExt` in place
of `Stops`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- `Stops p u`, or one of the block delimiters `=>`, `{`, `else`. -/
def StopsExt (p : Nat) (u : Token) : Prop :=
  Stops p u ∨ u ∈ [.fatarrow, .lbrace, .else_]

section

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprLoop

variable {α : Type}

/-- `ExprLoop.ChainOk` with `StopsExt` in place of `Stops`. -/
def ChainOkExt (K : Nat → α → List Token) (p : Nat) (u : Token) : List (Item α) → Prop
  | [] => True
  | .binI o _ :: rest => p ≤ binLvl o ∧ isRot o = false ∧
      StopsExt (binLvl o + 1) (headTok K u rest) ∧ ChainOkExt K p u rest
  | .getI _ :: rest => (∃ b rest', rest = .callI b :: rest') ∧ ChainOkExt K p u rest
  | .callI _ :: rest => ChainOkExt K p u rest
  | .callL b bs :: rest => (∀ c ∈ b :: bs, PlainHeadK (K 0 c)) ∧ ChainOkExt K p u rest

end

end Silmaril.Wasm.Wax.Full.Decompile.Param
