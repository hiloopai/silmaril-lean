module

public import Silmaril.Elf.Link.Storeld.SysLoader.ExampleDefs
public import Silmaril.Elf.Link.Storeld.SysLoader.Sha256
public import Silmaril.Elf.Link.Storeld.SysLoader.Thms
public import Silmaril.Elf.Link.Storeld.Example.Thms
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Example
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.ExampleRun

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.SysLoader.Example

open Silmaril.Elf.Link.Storeld.Example
open Silmaril.Elf.Link.Dyn.Proc (Ghost PState)
open Silmaril.Process.LPS (SyscallEffect)
open Silmaril.Machine.Execution (run)

theorem files_present : FilesPresent closure initial.model :=
  Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Example.files_present

/-- From a certified loader run on the three-file filesystem and return stack,
Open9 returns 7 and the counter advances to one. -/
theorem execution_of_run {digest : DigestFn} {effects : List SyscallEffect} {out : State}
    (core : Silmaril.X86.State) (ghost : Ghost) (schedule : Schedule)
    (pc : core.rip = rootBase + BitVec.ofNat 64 codeOffset) (sp : core.read .rsp = initialSP)
    (loadedRun : Run digest (plan schedule closure upstreamOrder place) effects initial out)
    (cert : TraceCertificate closure effects returnFrame) :
    StoreldLoaded closure ⟨core, out.mem⟩ ∧ out.model.fsys.image = filesystem ∧
      ∃ (n : Nat) (t : PState), run Silmaril.X86.Open9.step n ⟨core, out.mem⟩ = some t.m ∧
        returnedSeven t ∧ counterValue t = some 1 ∧ StoreldResident closure t.m ∧
        (closure.separation components).Inv t :=
  Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Example.execution_of_run core ghost schedule pc sp loadedRun cert

/-- A successful upstream-order syscall trace from the fixture filesystem and stack. -/
theorem exists_run :
    ∃ effects out, Run sha256 (plan .upstream closure upstreamOrder place) effects initial out :=
  Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Example.exists_run

/-- Load the three fixture files through LPS and enter the root in Open9. The
program returns 7 and increments the counter to one. -/
theorem execution_from_fs (core : Silmaril.X86.State) (ghost : Ghost)
    (pc : core.rip = rootBase + BitVec.ofNat 64 codeOffset) (sp : core.read .rsp = initialSP) :
    ∃ effects out, Run sha256 (plan .upstream closure upstreamOrder place) effects initial out ∧
      StoreldLoaded closure ⟨core, out.mem⟩ ∧ out.model.fsys.image = filesystem ∧
      ∃ (n : Nat) (t : PState), run Silmaril.X86.Open9.step n ⟨core, out.mem⟩ = some t.m ∧
        returnedSeven t ∧ counterValue t = some 1 ∧ StoreldResident closure t.m ∧
        (closure.separation components).Inv t :=
  Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Example.execution_from_fs core ghost pc sp

end Silmaril.Elf.Link.Storeld.SysLoader.Example
