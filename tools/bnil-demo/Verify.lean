module

import Silmaril.Proofs.Machine.BNIL.SailSound
import Silmaril.Proofs.Machine.BNIL.VeIRSound
public meta import Lean

open Lean Elab Command in
private meta def auditAxioms (decl : TSyntax `ident) : CommandElabM Unit := do
  let name ← liftCoreM (Elab.realizeGlobalConstNoOverloadWithInfo decl)
  elabCommand (← `(command| #print axioms $decl:ident))
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for axiomName in ← collectAxioms name do
    unless allowed.contains axiomName do
      throwErrorAt decl "unexpected axiom {axiomName} in {name}"

open Lean Elab Command in
elab "#audit " decl:ident : command => do
  elabCommand (← `(command| #check $decl:ident))
  auditAxioms decl

open Lean Elab Command in
elab "#audit_as " decl:ident " : " sig:term : command => do
  elabCommand (← `(command| #check (@$decl:ident : $sig:term)))
  auditAxioms decl

open Silmaril.Machine.BNIL

/-! ### Sail end-to-end simulation -/

#eval IO.println "   Sail end-to-end simulation"

#audit_as SailSound.sail_run_sound :
    ∀ {p : Program} {l : MemoryLayout} {tag : UInt64} {id : Nat} {args : List UInt64}
      {src srcFinal : State} {dst : SailIR.SailState} {fuel : Nat} {ret : UInt64},
      l.valid = true → SailSound.StateRel l src dst →
      run p l tag id args src fuel = .ok (ret, srcFinal) →
      ∃ dstFinal, SailIR.exec (Sail.compile p) l tag id args dst fuel = .ok (ret, dstFinal) ∧
        SailSound.MemRel l srcFinal.memory dstFinal ∧ dstFinal.trace = srcFinal.trace

#audit_as SailSound.sail_invocations_sound :
    ∀ {p : Program} {l : MemoryLayout} {calls : List Invocation} {src : State}
      {dst : SailIR.SailState} {fuel : Nat} {result : RunResult},
      l.valid = true → SailSound.StateRel l src dst →
      runInvocations p l calls src fuel = .ok result →
      ∃ next, SailIR.execInvocations (Sail.compile p) l calls dst fuel = .ok next ∧
        next.returns = result.returns ∧ next.state.trace = result.state.trace ∧
        next.state.snapshot.size = l.totalSize ∧ ∀ (i : Nat), i < l.totalSize →
          ∃ a, SailIR.memoryIndex l a 1 = .ok i ∧ next.state.snapshot[i]? = some (result.state.memory[a]?)

#audit_as SailSound.sail_trap_sound :
    ∀ {p : Program} {l : MemoryLayout} {tag : UInt64} {id : Nat} {args : List UInt64}
      {src : State} {dst : SailIR.SailState} {fuel : Nat} {err : String},
      l.valid = true → SailSound.StateRel l src dst →
      run p l tag id args src fuel = .error err →
      SailIR.exec (Sail.compile p) l tag id args dst fuel = .error err

#audit SailSound.sail_invocations_trap_sound

/-! ### VeIR lowering lemmas -/

open Silmaril.Proofs.Machine.BNIL.VeIRSound

#eval IO.println "   VeIR lowering lemmas (guarded shifts and memory accesses)"

#audit_as veir_shift_guarded_safe :
    ∀ (op : VeIRCore.BinOp) (w : VeIRCore.Width) (a count : UInt64),
      let inRange := VeIRCore.evalPred .ult VeIRCore.w64 count w.bits.toUInt64
      let safe := if inRange then count else 0
      mask w.bits safe = safe ∧ (∃ v, VeIRCore.evalBin op w a safe = .ok v)

#audit veir_shift_guarded_sound
#audit veir_regionDispatch_iff_contains

-- Add the two `#audit` commands here when Track B's end-to-end theorems land.
