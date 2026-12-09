module

public import Silmaril.Machine.BNIL.Ninja.Check
public import Silmaril.Machine.BNIL.Ninja.Witness
import Silmaril.Proofs.Machine.BNIL.Ninja.Run
import Silmaril.Proofs.Machine.BNIL.Ninja.Witness

public section

namespace Silmaril.Machine.BNIL.Ninja

variable {src : Lift} {l : MemoryLayout} {call : Invocation} {calls : List Invocation}
  {s : State} {out : Except String (UInt64 × State)} {result : Except String RunResult}
  {blocks : Nat}

/-- Finite runs and successful searches for a source block bound coincide. -/
theorem exec_iff : Exec src l call s out ↔ ∃ n, outcome? src l call s n = some out :=
  ⟨Proofs.Machine.BNIL.Ninja.outcome_complete,
    fun ⟨_, h⟩ => Proofs.Machine.BNIL.Ninja.outcome_sound h⟩

theorem outcomes_sound (ok : outcomes? src l calls s blocks = some result) :
    Execs src l calls s result :=
  Proofs.Machine.BNIL.Ninja.outcomes_sound ok

/-- Any sufficiently large core budget returns the same word and state or
    reports the same semantic fault. The source has no instruction budget. -/
theorem exec_sound (safe : src.safe = true) (valid : l.valid = true)
    (ran : Exec src l call s out) :
    out ≠ .error "instruction budget exhausted" ∧
    ∃ n, ∀ fuel ≥ n, run src.emit l call.tag call.target call.args s fuel = out :=
  Proofs.Machine.BNIL.Ninja.exec_sound safe valid ran

/-- A common bound suffices for all calls, including direct tail transfers.
    State equality includes initialization, all bytes and the ordered trace. -/
theorem execs_sound (safe : src.safe = true) (valid : l.valid = true)
    (ran : Execs src l calls s result) :
    result ≠ .error "instruction budget exhausted" ∧
    ∃ n, ∀ fuel ≥ n, runInvocations src.emit l calls s fuel = result :=
  Proofs.Machine.BNIL.Ninja.execs_sound safe valid ran

end Silmaril.Machine.BNIL.Ninja
