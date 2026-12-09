module

public import Silmaril.Process.Mt.X86.Ub.Defs
public meta import Silmaril.Process.Mt.X86.Ub.Defs
public meta import Silmaril.X86.Basic

/-!
# Examples: model UB versus architectural faults in the x86 dispatcher

Checked with `#guard` (compiled evaluation; the decoder chain is too large for kernel `decide`,
as in `Silmaril.Proofs.Process.Mt.Examples`). Code at `0x1000` (read, execute), data at `0x3000`
(read, write), no primitives and no library entries (`Env` default), so the dispatcher reaches
the decoder (`AtDecoder`) unless `rip` is at `syscall`.

1. **`cpuid` (`0F A2`)** is a valid user-mode instruction that `Str9FsXN` does not decode:
   `undecodedB` holds, so `mtXU` reports UB with reason `unsupported` and `mtX` (its erasure)
   `stop`. The existing executable scheduler (`exec1`) has no step there.
2. **`ud2` (`0F 0B`)** is decoded; it traps (`#UD`), an architectural fault. Not `Undecoded`:
   `mtXU` keeps it an ordinary `stop`.
3. **`mov rax, [0]`** is decoded and its data access is not permitted: a data fault, not
   `Undecoded`.
4. **`rip` in unmapped memory**: a fetch fault (`Ext8.fetch` reports `truncated`), not
   `Undecoded`.
5. `syscall` (`0F 05`) is not at the decoder (`AtDecoder` fails), whatever follows.
-/

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.X86.UbExamples

open Silmaril.X86 (Word Byte Reg)
open Silmaril.Process (Memory)
open Silmaril.Process.Mt.X86

/-- A thread core at `rip`, registers and flags zero. -/
def core (rip : Nat) : Core :=
  ⟨{ regs := fun _ => 0, rip := BitVec.ofNat 64 rip, flags := ⟨none, none, none, none, none, none⟩ },
    fun _ => 0⟩

/-- Code at `0x1000` (read, execute) followed by zero bytes, data at `0x3000` (read, write). -/
def mem (code : List Byte) : Memory :=
  let rx : Silmaril.Process.Permissions := ⟨true, false, true⟩
  let rw : Silmaril.Process.Permissions := ⟨true, true, false⟩
  let zeros := (List.range 0x40).map fun _ => (0 : Byte)
  ⟨[⟨0x1000, 0x1000, rx⟩, ⟨0x3000, 0x1000, rw⟩],
    Memory.install (Memory.install ∅ 0x3000 zeros) 0x1000 (code ++ zeros)⟩

/-- The decoder's view of a thread. -/
def xs (c : Core) (m : Memory) : Silmaril.X86.Sse9.XState := ⟨⟨c.core, m⟩, c.xmm⟩

def cpuidM : Memory := mem [0x0F, 0xA2]
def ud2M : Memory := mem [0x0F, 0x0B]
def loadM : Memory := mem [0x48, 0x8B, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00]
def syscallM : Memory := mem [0x0F, 0x05]

/-- At the decoder, as a Boolean (no primitives, no library entries). -/
def atDecoderB (c : Core) (m : Memory) : Bool := m.fetchBytes c.core.rip.toNat 2 != some syscallBytes

/-- How `Ext8.fetch` classifies the bytes at `rip`: `0` decoded by `Ext`, `1` a fetch fault
(`truncated`), `2` undecodable, `3` an `Ext8` form. -/
def fetchKind (c : Core) (m : Memory) : Nat :=
  match Silmaril.X86.Ext8.fetch m c.core.rip.toNat with
  | .inl (.decoded _ _) => 0
  | .inl .truncated => 1
  | .inl .undecodable => 2
  | .inr _ => 3

-- 1. `cpuid`: model UB (unsupported), and the existing scheduler stops.
#guard atDecoderB (core 0x1000) cpuidM
#guard fetchKind (core 0x1000) cpuidM == 2
#guard undecodedB (xs (core 0x1000) cpuidM)
#guard (Silmaril.X86.Str9FsXN.step (xs (core 0x1000) cpuidM)).isNone
-- 2. `ud2`: decoded, an architectural trap; not model UB.
#guard atDecoderB (core 0x1000) ud2M
#guard fetchKind (core 0x1000) ud2M == 0
#guard !undecodedB (xs (core 0x1000) ud2M)
#guard (Silmaril.X86.Str9FsXN.step (xs (core 0x1000) ud2M)).isNone
-- 3. `mov rax, [0]`: decoded, a data fault; not model UB.
#guard atDecoderB (core 0x1000) loadM
#guard fetchKind (core 0x1000) loadM == 0
#guard !undecodedB (xs (core 0x1000) loadM)
#guard (Silmaril.X86.Str9FsXN.step (xs (core 0x1000) loadM)).isNone
-- 4. `rip` unmapped: a fetch fault; not model UB.
#guard atDecoderB (core 0x9000) cpuidM
#guard fetchKind (core 0x9000) cpuidM == 1
#guard !undecodedB (xs (core 0x9000) cpuidM)
#guard (Silmaril.X86.Str9FsXN.step (xs (core 0x9000) cpuidM)).isNone
-- 5. `syscall` is dispatched before the decoder.
#guard !atDecoderB (core 0x1000) syscallM

end Silmaril.Proofs.Process.Mt.X86.UbExamples
