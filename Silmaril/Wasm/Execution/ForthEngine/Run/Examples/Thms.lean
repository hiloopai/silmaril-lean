module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Examples.Defs
import Silmaril.Wasm.Binary.Core.DecodeSound
import Silmaril.Wasm.Verify.Kernel.Defs

/-! # Decoding, validation and execution of the stateful module -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Examples

theorem decode_eq : Binary.Core.decode? bytes = some fixture := by kernel_rfl

theorem encodes : Binary.Core.Encodes bytes.data.toList fixture :=
  Binary.Core.decode?_sound decode_eq

theorem validate_eq : Validation.validate? fixture = some fixtureType := by kernel_rfl

theorem valid : Validation.ModuleOk fixture fixtureType :=
  Validation.validate?_sound validate_eq

/-- Zero fuel leaves the counter untouched. After a single poll, drive
resumes from that store, crosses another zero and returns one. Run then
returns the negative code unchanged. Drive propagates the next trap. -/
theorem drive_resumes :
    probe [("run", [.i32 0]), ("run", [.i32 1]), ("drive", []),
      ("run", [.i32 8]), ("drive", [])] =
      some [(status 0, 0), (status 0, 1), (status 1, 3),
        (status (-3), 4), (.trap, 5)] := by kernel_rfl

/-- Two polls exhaust the first budget. With all budget bits set, run
halts after one poll. Drive preserves the negative code and run retains
the write preceding its trap. -/
theorem run_halts :
    probe [("run", [.i32 2]), ("run", [.i32 0xffffffff]), ("drive", []), ("run", [.i32 3])] =
      some [(status 0, 2), (status 1, 3),
        (status (-3), 4), (.trap, 5)] := by kernel_rfl

end Silmaril.Wasm.Execution.ForthEngine.Run.Examples
