module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Wire.Defs
import Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Wire.Basic

public section

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Wire

open Silmaril.Servers.Redis (Bytes)
open Silmaril.Servers.Redis.Data (Limits Response Store)
open Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire (MultiFrame ExecFrame)

/-- The decoded list length equals the requested count `n`. -/
theorem decodeMixedLog_length {bytes : Bytes} {n : Nat} {slots : List MixedSlot}
    {suffix : Bytes} (h : decodeMixedLog bytes n = some (slots, suffix)) :
    slots.length = n :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Wire.decodeMixedLog_length h

/-- The executable `decodeMixedLog` agrees with `FramedSlots` from #9710:
the log decodes to `n` slots with suffix iff `FramedSlots` holds and the
slot count is `n`. -/
theorem decodeMixedLog_iff (bytes : Bytes) (n : Nat) (slots : List MixedSlot)
    (suffix : Bytes) :
    decodeMixedLog bytes n = some (slots, suffix) ↔
      FramedSlots bytes slots suffix ∧ slots.length = n :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Wire.decodeMixedLog_iff
    bytes n slots suffix

/-- The executable `decodeMixedPrefix` agrees with the relational
`MixedPrefixSpec`: the transaction prefix parses iff the MULTI frame, mixed
slot log (via `FramedSlots` from #9710) and EXEC frame all exist and compose
in order. -/
theorem decodeMixedPrefix_iff (bytes : Bytes) (n : Nat) (slots : List MixedSlot)
    (suffix : Bytes) :
    decodeMixedPrefix bytes n = some (slots, suffix) ↔
      MixedPrefixSpec bytes n slots suffix :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Wire.decodeMixedPrefix_iff
    bytes n slots suffix

/-- **End-to-end wire mixed EXEC replay iff.** `wireMixedExecReplay` succeeds
iff:

1. The wire bytes contain a MULTI frame, `n` eligible mixed frames and an EXEC
   frame (`MixedPrefixSpec`)
2. The decoded FIFO is nonempty (head :: tail)
3. `BatchResult` from #9710 holds for the batch, shared snapshot and store

This inherits the `TypedExec.atomicWith` bridge via
`atomicWith_iff_mixedExecBatch` from #9710. -/
theorem wireMixedExecReplay_iff (limits : Limits) (store₀ : Store) (bytes : Bytes)
    (n : Nat) (hn : 0 < n) (now : UInt64)
    (replies : List Response) (store₁ : Store) (suffix : Bytes) :
    wireMixedExecReplay limits store₀ bytes n hn now = some (replies, store₁, suffix) ↔
      WireMixedExecSpec limits store₀ bytes n now replies store₁ suffix :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Wire.wireMixedExecReplay_iff
    limits store₀ bytes n hn now replies store₁ suffix

/-- **Corollary: wire replay implies a single atomic outer EXEC step.**

If `wireMixedExecReplay` succeeds, the decoded mixed FIFO satisfies
`TypedExec.atomicWith (slotAtomic ...)` with the exact replies and final store.
The decoded slots, their `MixedPrefixSpec` framing and the
`TypedExec.atomicWith` witness are all returned. -/
theorem wireMixedExec_atomicWith {limits : Limits} {store₀ : Store} {bytes : Bytes}
    {n : Nat} {hn : 0 < n} {now : UInt64}
    {replies : List Response} {store₁ : Store} {suffix : Bytes}
    (h : wireMixedExecReplay limits store₀ bytes n hn now = some (replies, store₁, suffix)) :
    ∃ (head : MixedSlot) (tail : List MixedSlot),
      MixedPrefixSpec bytes n (head :: tail) suffix ∧
      Silmaril.Servers.Redis.Data.TypedExec.atomicWith (slotAtomic limits now) store₀
        (.exec (head :: tail)) (.exec replies) store₁ :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Wire.wireMixedExec_atomicWith h

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Wire

end
