module

public import Silmaril.Calculi.MLIRSSA.Ordered.State
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.State

/-!
# Validate ordered MLIR blocks by equality in Neel Krishnaswami's λ_iter

For fallible primitives or isolated choices use `eval_lower` and
`satisfaction`. For the standard MemRef buffer use `eval_memory` and
`memory_satisfaction` without changing the existing programs.
-/

public section

namespace Silmaril.MLIRSSA.Ordered

open Silmaril.SSA.RVSDG (Dialect Locals Tuple)
open Silmaril.SSA.RVSDG.OrderedRuntime.Structured (Values)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (StraightBlock)

variable {V : Type} {D : Dialect.{0,0} V PUnit} {g : Scope V} {b : Row V}
  (value : V → Type) (σ : Type)
  (step : ∀ {a b}, D a b → Tuple (Values value) a → StateM σ (Tuple (Values value) b))

theorem eval_state (c : StraightBlock D g b) (env : Locals (Values value) g) (s : σ) :
    eval (ofState value σ step) (lower (ofStraight c)) env s =
      .inr (c.val.runStraightLine step c.property env s) := by
  erw [eval_lower, run_straight]
  exact Proofs.state_eq value σ step c.val c.property env s

theorem state_satisfaction (c d : StraightBlock D g b) :
    (interpretation (ofState value σ step)).interpP (lower (ofStraight c)) =
      (interpretation (ofState value σ step)).interpP (lower (ofStraight d)) ↔
        c.val.runStraightLine step c.property = d.val.runStraightLine step d.property :=
  (satisfaction _ _ _).trans (Proofs.state_satisfaction value σ step c d)

variable {cells : Nat} {scope : Scope (MLIR.MemRef.ValueType cells)}
  {outs : Row (MLIR.MemRef.ValueType cells)}

/-- Exact for every typed input and initial buffer, even at zero result arity. -/
theorem eval_memory (c : MLIR.MemRef.Block cells scope outs)
    (env : Locals (Values (MLIR.MemRef.Value cells)) scope) (s : MLIR.MemRef.Buffer cells) :
    eval (memory cells) (lowerMemory c) env s = .inr (MLIR.MemRef.run c env s) :=
  eval_state _ _ (MLIR.MemRef.model cells).effect c env s

theorem memory_satisfaction (c d : MLIR.MemRef.Block cells scope outs) :
    (interpretation (memory cells)).interpP (lowerMemory c) =
      (interpretation (memory cells)).interpP (lowerMemory d) ↔
        MLIR.MemRef.run c = MLIR.MemRef.run d :=
  state_satisfaction _ _ (MLIR.MemRef.model cells).effect c d

open Silmaril.SSA.RVSDG.NestedTheta.Institution
open Silmaril.SSA.RVSDG.MLIR.Graph

/-- On stateless models, even the nested switches agree exactly with
the existing finite-return relation on grouped MLIR blocks. -/
theorem eval_stateless_iff {A : Stateless.Signature.{0,0} V} (m : Stateless.Model.{0,0,0} A)
    (c : Ordered.Block A.pure g b) (env : Locals (Values m.value) g) (y : Tuple (Values m.value) b) :
    eval (stateless m) (lower c) env () = .inr (y, ()) ↔ Feedback.Block.Exec m c.val env y := by
  erw [eval_lower]
  exact encode_injective.eq_iff.trans (Proofs.stateless_iff m c.val c.property env y)

end Silmaril.MLIRSSA.Ordered
