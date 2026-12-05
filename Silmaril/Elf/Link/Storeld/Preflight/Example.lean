module

public import Silmaril.Elf.Link.Storeld.Preflight.ExampleDefs
public import Silmaril.Elf.Link.Storeld.Upstream.Thms
public import Silmaril.Elf.Link.Storeld.SysLoader.Example
import Silmaril.Proofs.Elf.Link.Storeld.Preflight.Example
import Silmaril.Proofs.Elf.Link.Storeld.Preflight.Rejections

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Preflight.Example

open Silmaril.Elf.Link.Storeld.Example
open Silmaril.Elf.Link.Storeld.SysLoader (sha256)
open Silmaril.Elf.Link.Storeld.SysLoader.Example (filesystem initial returnFrame)
open Silmaril.Elf.Link.Dyn.Proc (Ghost PState)
open Silmaril.Machine.Execution (run)

theorem accepted : ∃ cert, check sha256 filesystem rootImage.name (some rootDigest) = .ok cert :=
  ⟨_, Silmaril.Proofs.Elf.Link.Storeld.Preflight.Example.accepted⟩

theorem execution (core : Silmaril.X86.State) (ghost : Ghost)
    (pc : core.rip = rootBase + BitVec.ofNat 64 codeOffset) (sp : core.read .rsp = initialSP) :
    ∃ entry out, Wrapper.Run sha256 filesystem rootImage.name (some rootDigest) [] [] initial
        returnFrame (.entered entry out) ∧ out.model.fsys.image = filesystem ∧
      ∃ (n : Nat) (t : PState), run Silmaril.X86.Open9.step n ⟨core, out.mem⟩ = some t.m ∧
        returnedSeven t ∧ counterValue t = some 1 :=
  Silmaril.Proofs.Elf.Link.Storeld.Preflight.Example.execution core ghost pc sp

theorem missing_rejected :
    check sha256 missingFs rootImage.name (some rootDigest) = .error (.notFound leafImage.name) :=
  Silmaril.Proofs.Elf.Link.Storeld.Preflight.Example.missing_rejected

theorem tamper_rejected :
    check sha256 tamperedFs rootImage.name (some rootDigest) = .error (.hashMismatch leafImage.name) :=
  Silmaril.Proofs.Elf.Link.Storeld.Preflight.Example.tamper_rejected

theorem cycle_rejected :
    check cycleDigest cyclicFs rootImage.name none = .error .cycle :=
  Silmaril.Proofs.Elf.Link.Storeld.Preflight.Example.cycle_rejected

theorem malformed_rejected :
    check sha256 malformedFs rootImage.name none = .error (.malformed rootImage.name) :=
  Silmaril.Proofs.Elf.Link.Storeld.Preflight.Example.malformed_rejected

end Silmaril.Elf.Link.Storeld.Preflight.Example
