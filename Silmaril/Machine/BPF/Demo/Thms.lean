module

public import Silmaril.Machine.BPF.Demo.Defs
import Silmaril.Proofs.Machine.BPF.Demo.Filter

public section
namespace Silmaril.Machine.BPF.Demo

/-- The two checkers and the byte compiler accept the same chain of artifacts. -/
theorem accepted :
    Classic.checkBytes .little source = some filter.toArray ∧
    Translation.compileBytes .little .big source = some target ∧
    ISA.Extended.fromBytes .big .linux618 (Translation.features filter) target = some program ∧
    Safety.checkBytes .big .linux618 (Translation.features filter) 32 target = true :=
  Proofs.Machine.BPF.Demo.accepted

/-- Fault freedom covers all bounded VM runs from initial states. Executing the
bytes on any flat packet with sufficient fuel also preserves the socket verdict. -/
theorem safe_and_agrees (packet : Array ISA.Byte) (fuel : Nat)
    (enough : Translation.budget filter.length ≤ fuel) :
    Safety.FaultFree program ∧
    ∃ h, Classic.eval filter.toArray (Translation.flat packet) = .halt h ∧
      result packet fuel = some (.exit (h.value.setWidth 64)) :=
  Proofs.Machine.BPF.Demo.safe_and_agrees packet fuel enough

/-- Matching tag, reversed tag and missing second byte. -/
theorem verdicts :
    result #[0xca, 0xfe] 27 = some (.exit 64) ∧
    result #[0xfe, 0xca] 27 = some (.exit 0) ∧
    result #[0xca] 27 = some (.exit 0) := by decide +kernel

end Silmaril.Machine.BPF.Demo
