module

public import Silmaril.Elf.Link.Storeld.Cli.Defs
public import Silmaril.Elf.Link.Storeld.Preflight.Thms
public import Silmaril.Elf.Link.Storeld.Upstream.Thms

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Cli

open Silmaril.Process.LPS
open SysLoader (DigestFn State)

variable {digest : DigestFn} {fs : Fs.FileSystem} {root : Fs.Path} {pin : Option Digest}
    {args : List Fs.Path}

/-- A rejection is the modeled wrapper outcome, before any loader runs. -/
theorem dispatch_error {e : Preflight.Error} (h : dispatch digest fs root pin args = .error e)
    (env : List Fs.Path) (s : State) (keep : Nat → Prop) :
    Wrapper.Run digest fs root pin env args s keep (.exited e.exitCode) := by
  unfold dispatch at h
  split at h <;> cases h
  exact .rejected (by assumption)

theorem dispatch_error_code {e : Preflight.Error}
    (_h : dispatch digest fs root pin args = .error e) :
    e.exitCode = 126 ∨ e.exitCode = 127 :=
  Preflight.error_exit_code e

/-- Dispatch happens only with a preflight certificate. The reported closure
is the certificate's discovery table. Upstream parses the argv as a verified
run of exactly this root and these arguments. -/
theorem dispatch_ok {acc : Accepted} (h : dispatch digest fs root pin args = .ok acc)
    (env : List Fs.Path) :
    (∃ cert, Preflight.check digest fs root pin = .ok cert ∧
      acc = Accepted.ofCert cert args) ∧
      acc.argv = Upstream.wrapperArgs root args ∧
      Upstream.parseCli env acc.argv =
        some ⟨⟨true, env.contains (DynElf.nm "STORELD_STATS=1")⟩, root, args⟩ := by
  unfold dispatch at h
  split at h <;> cases h
  exact ⟨⟨_, by assumption, rfl⟩, rfl, Upstream.wrapper_cli env root args⟩

end Silmaril.Elf.Link.Storeld.Cli
