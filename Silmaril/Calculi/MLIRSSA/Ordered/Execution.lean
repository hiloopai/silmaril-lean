module

public import Silmaril.Calculi.MLIRSSA.Ordered.Defs
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Execution

/-! # Full return, fault and state observations of acyclic ordered MLIR -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered

open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code StraightBlock)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D)
  {g : Scope V} {b : Row V} {Γ : SSA.Ctx (sig D)}

theorem acyclic_of_straight (c : Code D g b) (h : c.StraightLine) : Acyclic c :=
  Proofs.of_straight c h

def ofStraight (c : StraightBlock D g b) : Block D g b :=
  ⟨c.val, acyclic_of_straight c.val c.property⟩

/-- On the existing straight-line fragment, the two runners agree
including faults after state changes. -/
theorem run_straight (c : StraightBlock D g b) (env : Env M g) :
    run M (ofStraight c) env = c.val.runStraightLine M.step c.property env :=
  Proofs.straight_eq M c.val c.property env

theorem encode_injective {ε σ α : Type} : Function.Injective (@encode ε σ α) :=
  Proofs.encode_injective

/-- The tail environment is arbitrary, including when a switch arm
is embedded under additional binders. -/
theorem compile_correct (c : Code D g b) (hc : Acyclic c)
    (d : (interpretation M).ctx Γ) (env : Env M g) (s : M.State) :
    (interpretation M).interpP (compile c hc (Γ := Γ)) (d, (env, s)) =
      encode (execute M c hc env s) :=
  Proofs.compile_correct M c hc d env s

/-- Evaluate a typed target program on the original input and store. -/
def eval (t : Program D g b) (env : Env M g) (s : M.State) :
    (M.Fault × M.State) ⊕ (Data M b × M.State) :=
  (interpretation M).interpP t (PUnit.unit, (env, s))

theorem eval_lower (c : Block D g b) (env : Env M g) (s : M.State) :
    eval M (lower c) env s = encode (run M c env s) :=
  compile_correct M c.val c.property (Γ := []) PUnit.unit env s

/-- An equality certificate for the generated terms validates the
original programs on all inputs and stores. Conversely every such
semantic equality is reflected by the standard interpretation. -/
theorem satisfaction (c d : Block D g b) :
    (interpretation M).interpP (lower c) = (interpretation M).interpP (lower d) ↔
      run M c = run M d :=
  Proofs.satisfaction M c d

end Silmaril.MLIRSSA.Ordered
