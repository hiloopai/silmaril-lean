module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Observations

/-! # Project a labelled tree onto its finite results -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces

open Silmaril.SSA.RVSDG (Dialect)
open _root_.SSA (Tree)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D) {X : Type}

/-- Forget the path to each return. Silent divergence, disabled
requests and infinite streams contribute no elements. -/
def outputs (t : Tree (Reply M) X) : Set X :=
  {x | ∃ es, (treeLTS M X).MTr t es (Tree.ret x)}

/-- Repackage the same variable values in the free interpretation. -/
noncomputable def treeCtx : (Γ : SSA.Ctx (sig D)) → (interpretation M).ctx Γ → (free M).interp.ctx Γ
  | [], _ => .unit
  | _ :: Γ, p => (treeCtx Γ p.1, p.2)

end Silmaril.MLIRSSA.Ordered.Loops.Traces
