module

public import Silmaril.SSA.MLIRSSA.CF.Transfer.Thms
public import Silmaril.Calculi.MLIRSSA.CF.Institution.Thms

/-! Unbounded SSA observations certified by agreement of MLIR block transfers. -/

public section

namespace Silmaril.MLIRSSA.CF.Transfer

open MLIR.Arith (Env Width)
open MLIR.Pure (OpSignature Eval)
open MLIR.CF.SwitchAssert (Cfg Outcome)
open Presentation (encoded)

universe u

variable {D : List (List Width)} {I R : List Width} {O P : OpSignature}
  {B : List Width → List Width → Type u}

theorem ordered_returns (g : MLIR.CF.Ordered.Cfg B (Label D) I R)
    (ev : ∀ {A K}, B A K → Env A → Id (Env K)) (h : Graph O D I R) (ew : Eval O)
    (cert : ordered g ev = basic h ew) :
    returns ew h = (fun x y => ∃ n, g.run ev n x = some y) := by
  funext x y
  simp only [returns, ordered_basic g ev h ew cert]

theorem switch_returns (g : Cfg P (Label D) I R) (ev : Eval P) (h : Graph O D I R) (ew : Eval O)
    (cert : switches g ev = switches (Cfg.embed h) ew) :
    returns ew h = (fun x y => Outcome.returned y ∈ g.denotePart ev x) := by
  funext x y
  simp only [returns, Cfg.mem_denotePart_iff, switch_basic g ev h ew cert, Option.map_eq_some_iff,
    Outcome.returned.injEq, exists_eq_right]

/-- Validating against a Basic graph excludes abort at every input. -/
theorem no_abort (g : Cfg P (Label D) I R) (ev : Eval P) (h : Graph O D I R) (ew : Eval O)
    (cert : switches g ev = switches (Cfg.embed h) ew) (x : Env I) :
    Outcome.aborted ∉ g.denotePart ev x := by
  simp [Cfg.mem_denotePart_iff, switch_basic g ev h ew cert, Option.map_eq_some_iff]

variable (p : Presentation) {a : Interface} (h : Program O a) (M : Model O)

/-- Includes all possible native exits. Neither graph has to terminate. -/
theorem ordered_observe (g : MLIR.CF.Ordered.Cfg B (Label h.1) a.inputs a.outputs)
    (ev : ∀ {A K}, B A K → Env A → Id (Env K)) (cert : ordered g ev = basic h.2 M.eval) :
    p.observe M (p.compile h) = encoded M.eval (fun x y => ∃ n, g.run ev n x = some y) := by
  rw [Presentation.observe_compile, ordered_returns g ev h.2 M.eval cert]

theorem switch_observe (g : Cfg P (Label h.1) a.inputs a.outputs) (ev : Eval P)
    (cert : switches g ev = switches (Cfg.embed h.2) M.eval) :
    p.observe M (p.compile h) = encoded M.eval (fun x y => Outcome.returned y ∈ g.denotePart ev x) := by
  rw [Presentation.observe_compile, switch_returns g ev h.2 M.eval cert]

end Silmaril.MLIRSSA.CF.Transfer
