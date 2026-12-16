module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Compiler

/-! # Supply native scalar operations to the ordered runner -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures

open Silmaril.MLIR

variable {O : Pure.OpSignature} {I : List Arith.Width} {σ ε : Type}

/-- An optional stateful reading of native scalar opcode signatures. -/
abbrev Handler (O : Pure.OpSignature) (σ ε : Type) :=
  ∀ {args w}, O args w → Arith.Env args → EStateM ε σ (BitVec w.val)

/-- Preserve the updated store on a fault. -/
def ordered (h : Handler O σ ε) : Ordered.Model (Instr O) where
  value := Empty.elim
  State := σ
  Fault := ε
  step
    | .call (Γ := args) op, xs, s =>
      match h op (decodeWords Empty.elim args xs) s with
      | .error e u => .error e u
      | .ok v u => .ok (.cons ⟨v.toFin⟩ .nil) u

/-- The original SCF evaluator is total at each primitive. The effect
trace records its invocations, including unused results. -/
def pureOps (ev : Pure.Eval O) : Ordered.Model (Instr O) :=
  ordered (σ := Unit) (ε := Empty) (fun op xs s => .ok (ev op xs) s)

abbrev total (ev : Pure.Eval O) := deterministic (pureOps ev)

def answer (ev : Pure.Eval O) (xs : Arith.Env I) : Result (total ev) (row I) :=
  .inr (pack (total ev) xs, ())

end Silmaril.MLIRSSA.Ordered.Loops.Captures
