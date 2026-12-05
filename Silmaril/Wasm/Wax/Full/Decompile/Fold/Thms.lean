module

public import Silmaril.Wasm.Wax.Full.Decompile.Fold.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Fold

@[expose] public section

/-! # Expression recovery loses nothing

`flatten` is a constructive left inverse of `fold`, for every oracle and every state: every
instruction sequence (valid or not, with dead code and polymorphic stacks) is recovered
exactly from its folded form. Consequently `fold` is injective, and a fold result determines
the code it came from.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Fold

open Silmaril.Wasm

variable {σ : Type}

/-- **Losslessness.** Flattening the folded forest gives back the instruction sequence. -/
theorem flatten_fold (O : Oracle σ) (s : σ) (e : List Instr) : flattenList (fold O s e) = e :=
  Proofs.Wasm.Wax.Full.Decompile.Fold.flatten_fold O s e

/-- Distinct sequences fold to distinct forests. -/
theorem fold_injective (O : Oracle σ) (s : σ) : Function.Injective (fold O s) := fun e e' h => by
  rw [← flatten_fold O s e, ← flatten_fold O s e', h]

/-- The head of a node with its bodies put back is the original instruction. -/
theorem withBodies_head (i : Instr) : withBodies (head i) i.bodies = i := by
  cases i <;> rfl

/-- A node never takes more arguments than its operand count. -/
theorem takeArgs_length_le (n : Nat) (stk : List Entry) : (takeArgs n stk).1.length ≤ n :=
  Proofs.Wasm.Wax.Full.Decompile.Fold.takeArgs_length_le n stk

end Silmaril.Wasm.Wax.Full.Decompile.Fold
