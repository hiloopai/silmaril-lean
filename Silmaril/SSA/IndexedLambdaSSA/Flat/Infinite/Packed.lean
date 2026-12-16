module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Paths
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.FlatDispatcher.Execution.Divergence.Thms

/-! # May-divergence after packing a typed flat graph with no captures -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Padding

open Silmaril.Isotope
open LambdaSSA.Semantics (Env)

universe u v w x
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {p : Profile} {b B e : Nat}
  {g : FiniteCFG p Φ b e 0} {h : LambdaSSA.FiniteCFG Φ B e 0} {R : Fin B → τ} {D : Fin e → τ}
  {α : Type w} {σ : Type x} {instr : Φ → Value α → σ → Value α → σ → Prop}
  {prim : Φ → Value α → σ → Prop} {env : Env α} {s : σ}

theorem packed_internal_iff (d : Padding g h) (typed : h.HasType .nil R D) :
    LambdaSSA.Semantics.Diverges instr
      (.region env (LambdaSSA.FiniteCFG.packedExecutionRegion typed) s) ↔
      RunsForever instr env g s :=
  (LambdaSSA.FiniteCFG.packedExecution_diverges_iff typed).trans d.internal_iff

/-- Packing may change the intermediate control points. This compares
existence of divergence, without asserting pointwise identity after packing. -/
theorem packed_external_iff (d : Padding g h) (typed : h.HasType .nil R D) :
    LambdaSSA.Semantics.External.Diverges instr prim
      (.region env (LambdaSSA.FiniteCFG.packedExecutionRegion typed) s) ↔
      RunsForever instr env g s ∨ ReachesPrimitive instr prim env g s :=
  (LambdaSSA.FiniteCFG.packedExecution_external_diverges_iff typed).trans d.external_iff

end Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Padding
