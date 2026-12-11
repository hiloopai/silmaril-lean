module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Finite.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Institution.Thms

/-! # Independent institutions of primitive executions and least block solutions -/

@[expose] public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Paths

open Silmaril.Elgot Silmaril.Semantics.NondeterministicTrace

variable {M : Type → Type} {W : Type}
  [Monoid W] [Monad M] [LawfulMonad M] [Iterate M] [LawfulElgotMonad M]
  (E : TraceView M W) (V K α : Type) [DecidableEq V] [DecidableEq K]

/-- Truth compares sets from the least solutions of the block equations. -/
def denotational : Reading V K M α (E.Observations (K × α)) where
  read := E.read
  faithful := E.faithful
  rtl g m σ := rtlLeast E m.val g σ obs
  ssa g m σ := ssaLeast E m.val g.graph (fun x => σ x.1)
  rtl_eq _ _ _ := by rw [rtlLeast_eq, denoteRTL_eq_run]; rfl
  ssa_eq _ _ _ := by rw [ssaLeast_eq, denoteSSA_eq_run]; rfl

/-- Truth compares sets of outcomes of inductive primitive paths. -/
def operational : Reading V K M α (E.Observations (K × α)) where
  read := E.read
  faithful := E.faithful
  rtl g m σ := rtlPaths E m.val g σ obs
  ssa g m σ := ssaPaths E m.val g.graph (fun x => σ x.1)
  rtl_eq g m σ := (rtlAdequate E _ _ _ _).trans ((denotational E V K α).rtl_eq g m σ)
  ssa_eq g m σ := (ssaAdequate E _ _ _).trans ((denotational E V K α).ssa_eq g m σ)

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Paths
