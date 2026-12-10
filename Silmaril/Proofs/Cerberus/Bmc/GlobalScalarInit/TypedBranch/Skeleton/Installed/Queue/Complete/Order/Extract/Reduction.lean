module

public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Meta.Tactic.Cleanup
public meta import Lean.Meta.Tactic.Revert
public meta import Lean.Meta.Tactic.AuxLemma

/-! As in Wasm.Verify.Kernel, let the kernel check reflexivity directly.
The resolver runs on symbolic typed bodies. No decidable equality on
those bodies and no external evaluation are needed. -/

open Lean Meta Elab Tactic in
elab "resolve_refl" : tactic => do
  liftMetaTactic1 fun g => do
    let g ← g.cleanup
    let (_, g) ← g.revert (clearAuxDeclsInsteadOfRevert := true) (← g.getDecl).lctx.getFVarIds
    return g
  closeMainGoalUsing `resolve_refl fun ty _ => do
    let ty ← instantiateMVars ty
    let pf ← forallTelescope ty fun xs body => do
      let some (_, lhs, _) := body.eq? | throwError "expected an equation"
      mkLambdaFVars xs (← mkEqRefl lhs)
    let n ← withOptions (Elab.async.set · false) do mkAuxLemma [] ty pf
    return mkConst n
