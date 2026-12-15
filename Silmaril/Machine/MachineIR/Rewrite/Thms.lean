module

public import Silmaril.Machine.MachineIR.Rewrite.Defs
public import Silmaril.Machine.MachineIR.Thms
import Silmaril.Proofs.Machine.MachineIR.Rewrite

/-! Rewrites preserve the entire machine result. A backend need only
justify the operations for which it actually returns an interpreter. -/

public section
namespace Silmaril.Machine.MachineIR.Rewrite

theorem clear_den (env : Silmaril.X86.Bir9.Env) (e : Silmaril.X86.Bir9.E) :
    (clear e).den env = e.den env :=
  Proofs.Machine.MachineIR.Rewrite.clear_den env e

theorem normalize_eval (op : Op) (s : State) : (normalize op).eval s = op.eval s :=
  Proofs.Machine.MachineIR.Rewrite.normalize_eval op s

theorem check_sound {a b : Op} (h : check a b = true) : b.eval = a.eval :=
  Proofs.Machine.MachineIR.Rewrite.check_sound h

theorem propose_sound {candidates : Op → Option Op} {op : Op} {f : State → Result}
    (h : propose candidates op = some f) : f = op.eval :=
  Proofs.Machine.MachineIR.Rewrite.propose_sound h

theorem select_sound (backends : List Backend)
    (sound : ∀ backend ∈ backends, ∀ op f, backend op = some f → f = op.eval) :
    select backends = Op.eval :=
  Proofs.Machine.MachineIR.Rewrite.select_sound backends sound

theorem step_eq (backends : List Backend)
    (sound : ∀ backend ∈ backends, ∀ op f, backend op = some f → f = op.eval)
    (table : Table) : step backends table = checkedStep (lookup table) := by
  rw [step, select_sound backends sound]
  rfl

theorem run_sound (backends : List Backend)
    (sound : ∀ backend ∈ backends, ∀ op f, backend op = some f → f = op.eval)
    (table : Table) (n : Nat) (s : State) {out : Result}
    (h : run (step backends table) n s = .ok out) : run sourceStep n s = .ok out := by
  rw [step_eq backends sound] at h
  exact MachineIR.run_sound _ _ _ h

end Silmaril.Machine.MachineIR.Rewrite
