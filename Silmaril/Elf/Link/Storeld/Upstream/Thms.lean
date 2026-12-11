module

public import Silmaril.Elf.Link.Storeld.Upstream.Defs
import Silmaril.Proofs.Elf.Link.Storeld.Upstream.Sound

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Upstream

open Silmaril.Process.LPS
open SysLoader (DigestFn Placement)

variable {digest : DigestFn} {fs : Fs.FileSystem} {root : Fs.Path} {pin : Option Digest}
variable {cert : Preflight.PreflightCert digest fs root pin}

theorem wrapper_cli (env : List Fs.Path) (root : Fs.Path) (args : List Fs.Path) :
    parseCli env (wrapperArgs root args) =
      some ⟨⟨true, env.contains (DynElf.nm "STORELD_STATS=1")⟩, root, args⟩ := rfl

theorem discover_eq_preflight (_accepted : Preflight.check digest fs root pin = .ok cert) :
    discover digest fs root = .ok cert.discovery ∧
      cert.toLayout.bindings = Preflight.discoveryBindings cert.discovery :=
  Silmaril.Proofs.Elf.Link.Storeld.Upstream.discover_eq_preflight

/-- The phase-2 plan labels of the two loader passes. Pure observations are
included so the equality transfers the corresponding successful LPS run. -/
theorem trace_eq_plan (c : Closure) (bfs : List c.Index) (place : c.Index → Placement) :
    program c bfs place = SysLoader.plan .upstream c bfs place :=
  Silmaril.Proofs.Elf.Link.Storeld.Upstream.trace_eq_plan c bfs place

end Silmaril.Elf.Link.Storeld.Upstream

namespace Silmaril.Elf.Link.Storeld.Wrapper

open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines (SameMemoryAt)
open SysLoader (DigestFn Placement State)
open Upstream (Outcome entryAddress)

variable {digest : DigestFn} {fs : Fs.FileSystem} {root : Fs.Path} {pin : Option Digest}
variable {cert : Preflight.PreflightCert digest fs root pin}

theorem loaded_of_entered {env argv : List Fs.Path} {s out : State} {keep : Nat → Prop}
    {entry : Word} (checked : Preflight.check digest fs root pin = .ok cert)
    (bases : cert.Index → Word) (spans : Preflight.SpanLayout cert bases)
    (place : (cert.toClosure bases).Index → Placement)
    (placement : SysLoader.PlanPlacement .upstream (cert.toClosure bases) place keep)
    (image : s.model.fsys.image = fs) (core : Silmaril.X86.State)
    (run : Upstream.Run digest env argv (cert.toClosure bases) (cert.closureOrder bases) place s
      (.entered entry out)) :
    entry = entryAddress (cert.toClosure bases) ∧
    StoreldLoaded (cert.toClosure bases) ⟨core, out.mem⟩ ∧
    (∀ a, keep a → SameMemoryAt s.mem out.mem a) ∧ out.model.fsys.image = fs := Silmaril.Proofs.Elf.Link.Storeld.Upstream.loaded_of_entered checked bases spans place placement image core run

theorem sound {digest : DigestFn} {fs : Fs.FileSystem} {root : Fs.Path} {pin : Option Digest}
    {env args : List Fs.Path} {s : State} {keep : Nat → Prop} {outcome : Outcome}
    (image : s.model.fsys.image = fs) (core : Silmaril.X86.State)
    (run : Run digest fs root pin env args s keep outcome) :
    match outcome with
    | .exited status => status = 126 ∨ status = 127 ∨ status = 2
    | .entered entry out =>
      ∃ (cert : Preflight.PreflightCert digest fs root pin) (bases : cert.Index → Word),
        Preflight.check digest fs root pin = .ok cert ∧
        entry = entryAddress (cert.toClosure bases) ∧
        StoreldLoaded (cert.toClosure bases) ⟨core, out.mem⟩ ∧
        (∀ a, keep a → SameMemoryAt s.mem out.mem a) ∧ out.model.fsys.image = fs :=
  Silmaril.Proofs.Elf.Link.Storeld.Upstream.wrapper_sound image core run

end Silmaril.Elf.Link.Storeld.Wrapper
