import Lean

/-! Kernel-only measurement for `bench.py` (prepended to the generated file; not a library module).

`#kbench "label" mode runs : lhs = rhs` elaborates the equation once, builds a theorem and asks
the kernel to check it `runs` times with `Kernel.Environment.addDeclCore`, without adding it to
the environment. Elaboration, instance search and `decide`'s `Decidable` synthesis are outside
the measured region. Modes:

* `decide`: `Eq.refl true : decide (lhs = rhs) = true` (what `decide +kernel` sends).
* `rfl`: `Eq.refl lhs : lhs = rhs` (definitional unfolding, lazy delta in the kernel).

Each run reports wall-clock milliseconds and heartbeats (thousands of small allocations, Lean's
deterministic `maxHeartbeats` unit) for the kernel call only. -/

open Lean Elab Command Meta

syntax (name := kbench) "#kbench " str ident num " : " term : command

private def kernelRun (env : Environment) (decl : Declaration) : CommandElabM (Float × Nat) := do
  let h0 ← IO.getNumHeartbeats
  let t0 ← IO.monoNanosNow
  match Kernel.Environment.addDeclCore env.toKernelEnv 0 100000 decl none with
  | .ok _ => pure ()
  | .error e => throwError "kernel rejected: {← liftCoreM <| (e.toMessageData {}).toString}"
  let t1 ← IO.monoNanosNow
  let h1 ← IO.getNumHeartbeats
  return ((t1 - t0).toFloat / 1e6, (h1 - h0) / 1000)

@[command_elab kbench] def elabKBench : CommandElab := fun stx => do
  let label := stx[1].isStrLit?.getD ""
  let mode := stx[2].getId
  let runs := stx[3].isNatLit?.getD 3
  let (ty, val) ← liftTermElabM do
    let p ← Term.elabTerm stx[5] (some (mkSort .zero))
    Term.synthesizeSyntheticMVarsNoPostponing
    let p ← instantiateMVars p
    if mode == `decide then
      let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
      let ty ← mkEq (mkApp2 (mkConst ``Decidable.decide) p inst) (mkConst ``Bool.true)
      return (ty, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
    else if mode == `rfl then
      let some (_, lhs, _) := p.eq? | throwError "not an equation"
      return (p, ← mkEqRefl lhs)
    else throwError "unknown mode {mode}"
  let decl := Declaration.thmDecl { name := `_kbench, levelParams := [], type := ty, value := val }
  let env ← getEnv
  let mut times := #[]
  let mut beats := #[]
  for _ in [0:runs] do
    let (t, h) ← kernelRun env decl
    times := times.push t
    beats := beats.push h
  let sorted := times.qsort (· < ·)
  logInfo m!"KBENCH\t{label}\t{mode}\t{sorted[sorted.size / 2]!}\t{sorted[0]!}\t{beats[0]!}\t{times.toList}"
