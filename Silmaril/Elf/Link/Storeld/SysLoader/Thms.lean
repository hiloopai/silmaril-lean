module

public import Silmaril.Elf.Link.Storeld.SysLoader.Replay
public import Silmaril.Process.LPS.LoaderMm.Thms
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Sound
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Filesystem
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Certificate

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.SysLoader

open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines (SameMemoryAt)

theorem checkImageEffects_sound {c : Closure} {effects : List SyscallEffect}
    (checked : checkImageEffects c effects = true) : ImageEffects c effects :=
  Silmaril.Proofs.Elf.Link.Storeld.SysLoader.checkImageEffects_sound checked

theorem run_filesystem {digest : DigestFn} {ops : List Op} {effects : List SyscallEffect}
    {s out : State} (run : Run digest ops effects s out) :
    out.model.fsys.image = s.model.fsys.image :=
  Silmaril.Proofs.Elf.Link.Storeld.SysLoader.run_filesystem run

/-- A successful loader plan with a checked effect trace establishes Phase 1's
predicate and preserves every observation in the caller's frame. -/
theorem loaded_of_run {c : Closure} {digest : DigestFn} {effects : List SyscallEffect}
    {s out : State} {keep : Nat → Prop} (core : Silmaril.X86.State) (valid : c.Valid)
    (schedule : Schedule) (order : List c.Index) (place : c.Index → Placement)
    (run : Run digest (plan schedule c order place) effects s out)
    (cert : TraceCertificate c effects keep) :
    StoreldLoaded c ⟨core, out.mem⟩ ∧ (∀ a, keep a → SameMemoryAt s.mem out.mem a) ∧
      out.model.fsys.image = s.model.fsys.image := by
  obtain ⟨loaded, frame⟩ := Silmaril.Proofs.Elf.Link.Storeld.SysLoader.sound core valid run cert
  exact ⟨loaded, frame, run_filesystem run⟩

end Silmaril.Elf.Link.Storeld.SysLoader
