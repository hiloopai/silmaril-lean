module

public import Silmaril.Process.Mt.X86.Defs
public import Silmaril.Process.Mt.Ub.Defs

/-!
# The multithreaded x86-64 process with explicit model UB

`mtX X` (`Mt/X86`) sends every state `Str9FsXN.step` cannot run to `UOut.stop`. That covers
architectural faults (a data access that is not permitted, `#DE`, `ud2`, a fetch from memory that
is not executable) **and** bytes the model does not decode: an instruction outside the supported
fragment. The second is a limitation of the model. Real hardware may execute those bytes
normally (`cpuid`, say) or raise `#UD`; the model does not say which, and does not claim UB of
the program or the hardware.

`mtXU X : UIsaU γ` separates the two:

* `Undecoded x`: **no decoder of `Str9FsXN`'s fetch chain reads the bytes at `rip`**: `Ext8.fetch`
  reports `undecodable` (so the length decoder neither ran out of fetchable bytes nor found an
  `Ext`/`Ext8` form; a fetch fault is `truncated`, not this) and each later family's fetch returns
  `none` ("not a form of this family"; `some none`, a decoded form that is not fetchable, is a
  fetch fault and is not `Undecoded`). Then `Str9FsXN.step x = none` (`Thms`:
  `step_none_of_undecoded`).
* `AtDecoder X c m`: the dispatcher of `Mt/X86`'s `step` reaches the instruction decoder: `rip` is
  not a primitive entry, not a library entry, and not at `syscall`.
* `Unsupported X c m := AtDecoder X c m ∧ Undecoded ⟨⟨c.core, m⟩, c.xmm⟩`.
* `mtXU X`: in an `Unsupported` state, no ordinary outcome and UB with reason `unsupported`;
  everywhere else **exactly** `mtX X`'s outcomes (`stop` included, for genuine faults) and no UB.

So `(mtXU X).erase = mtX X` (`Thms`: `mtXU_erase`): the existing process model is the erasure of
the explicit one, and every theorem about `mtX` reads as a theorem about `mtXU` with UB taken as a
fault.

**Not separated** (they stay ordinary `stop`, i.e. conservatively faults): every decoded
instruction that `Str9FsXN.step` cannot complete, whatever the reason its executor had (a data
fault, `#DE`, a trap, or a condition read from a flag the model leaves undefined, which is a
model limitation too), a decoded form whose bytes are not fetchable, a primitive with an
unreadable return address, and a library contract returning `none`. Separating the
undefined-flag case needs the decoder chain to report its outcome rather than `Option`.

`undecodedB` is a Boolean version for compiled evaluation (`#guard`); the decoder chain is too
large for kernel `decide`, as `Silmaril.Proofs.Process.Mt.Examples` notes.
-/

@[expose] public section

namespace Silmaril.Process.Mt.X86

open Silmaril.X86 (Word Byte)
open Silmaril.X86.Sse9 (XState)

/-- **No decoder of `Str9FsXN`'s chain reads the bytes at `rip`.** -/
def Undecoded (x : XState) : Prop :=
  Silmaril.X86.Ext8.fetch x.m.memory x.m.core.rip.toNat = .inl .undecodable ∧
    Silmaril.X86.Ext9.fetchNew x.m.memory x.m.core.rip.toNat = none ∧
    Silmaril.X86.Str9.fetchStr x.m.memory x.m.core.rip.toNat = none ∧
    Silmaril.X86.Str9Fs.fetchNew x.m.memory x.m.core.rip.toNat = none ∧
    Silmaril.X86.Sse9.fetchSse x.m.memory x.m.core.rip.toNat = none ∧
    Silmaril.X86.Str9FsX.fetchStosd x.m.memory x.m.core.rip.toNat = none ∧
    Silmaril.X86.Narrow9.fetchNew x.m.memory x.m.core.rip.toNat = none

/-- `Undecoded`, as a Boolean. -/
def undecodedB (x : XState) : Bool :=
  (match Silmaril.X86.Ext8.fetch x.m.memory x.m.core.rip.toNat with
    | .inl .undecodable => true
    | _ => false) &&
    (Silmaril.X86.Ext9.fetchNew x.m.memory x.m.core.rip.toNat).isNone &&
    (Silmaril.X86.Str9.fetchStr x.m.memory x.m.core.rip.toNat).isNone &&
    (Silmaril.X86.Str9Fs.fetchNew x.m.memory x.m.core.rip.toNat).isNone &&
    (Silmaril.X86.Sse9.fetchSse x.m.memory x.m.core.rip.toNat).isNone &&
    (Silmaril.X86.Str9FsX.fetchStosd x.m.memory x.m.core.rip.toNat).isNone &&
    (Silmaril.X86.Narrow9.fetchNew x.m.memory x.m.core.rip.toNat).isNone

variable {γ : Type}

/-- The dispatcher of `step` reaches the instruction decoder. -/
def AtDecoder (X : Env γ) (c : Core) (m : Memory) : Prop :=
  X.prims.find? (·.1 == c.core.rip) = none ∧ X.libs.find? (·.1 == c.core.rip) = none ∧
    m.fetchBytes c.core.rip.toNat 2 ≠ some syscallBytes

/-- **The model has no semantics for the thread's next instruction.** -/
def Unsupported (X : Env γ) (c : Core) (m : Memory) : Prop :=
  AtDecoder X c m ∧ Undecoded ⟨⟨c.core, m⟩, c.xmm⟩

/-- **The multithreaded x86-64 user ISA with explicit model UB.** -/
def mtXU (X : Env γ) : UIsaU γ where
  St := Core
  step t c m g o := step X t c m g o ∧ ¬ Unsupported X c m
  ended := X.ended
  ub _ c m _ ρ := ρ = .unsupported ∧ Unsupported X c m

end Silmaril.Process.Mt.X86
