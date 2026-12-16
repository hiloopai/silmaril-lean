module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Runs
public import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Packed

/-! # Control points of the native singleton dispatcher -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Packed

open Silmaril.Isotope Flat.Infinite
open LambdaSSA.Region (packedExitValue)
open LambdaSSA.Region.SyntacticCategory (iterationBody)

universe u v w x
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {α : Type w} {σ : Type x}
  {b e n : Nat} {R : Fin b → τ} {D : Fin e → τ} {β : BoundCtx τ n}
  {h : LambdaSSA.FiniteCFG Φ b e n}

/-- A jump goes to dispatcher zero. Its payload now includes the original
block number. Machine state (including any history) is unchanged. -/
def encode : Point α σ → Point α σ
  | .entry => .entry
  | .block i a t => .block 0 (packedExitValue i a) t

/-- The literal entry and row of the native packed execution. -/
abbrev entry (h : LambdaSSA.FiniteCFG Φ b e n) : LambdaSSA.Region Φ :=
  iterationBody (LambdaSSA.FiniteCFG.routedFlat b h.entry)

abbrev rows (typed : h.HasType β R D) : Fin 1 → LambdaSSA.Region Φ :=
  fun _ => iterationBody (LambdaSSA.FiniteCFG.packedDispatcherRegion typed)

theorem execution_eq (typed : h.HasType β R D) :
    LambdaSSA.FiniteCFG.packedExecutionRegion typed = .cfg (entry h) 1 (rows typed) := rfl

/-- A *completed* recurrence step of the actual code. Administrative
case/let reductions are inside one transfer. -/
abbrev transfer (instr : Φ → Value α → σ → Value α → σ → Prop)
    (env : LambdaSSA.Semantics.Env α) (typed : h.HasType β R D) (s : σ) :=
  Next instr env (entry h) (rows typed) s

end Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Packed
