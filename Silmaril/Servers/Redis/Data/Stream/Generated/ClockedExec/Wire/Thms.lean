module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire.Defs
import Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire.Basic

public section

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire

/-- `readMulti` succeeds at exactly the bytes that begin with a `MultiFrame`. -/
theorem readMulti_iff (bytes sfx : Bytes) :
    readMulti bytes = some sfx ↔
      ∃ multiWire, MultiFrame multiWire ∧ bytes = multiWire ++ sfx :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire.readMulti_iff bytes sfx

/-- `readExec` succeeds at exactly the bytes that begin with an `ExecFrame`. -/
theorem readExec_iff (bytes sfx : Bytes) :
    readExec bytes = some sfx ↔
      ∃ execWire, ExecFrame execWire ∧ bytes = execWire ++ sfx :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire.readExec_iff bytes sfx

/-- The executable `decodePrefix` agrees with the relational `PrefixSpec`:
the transaction prefix parses iff the MULTI frame, generated-XADD serial log
and EXEC frame all exist and compose in order. -/
theorem decodePrefix_iff (bytes : Bytes) (n : Nat) (commands : List Generated.Command)
    (suffix : Bytes) :
    decodePrefix bytes n = some (commands, suffix) ↔ PrefixSpec bytes n commands suffix :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire.decodePrefix_iff bytes n commands suffix

/-- **End-to-end wire EXEC replay iff.** `wireExecReplay` succeeds iff:

1. The wire bytes contain a MULTI frame, `n` generated-XADD frames and an EXEC
   frame (`PrefixSpec`)
2. The decoded FIFO is nonempty (head :: tail with length = n)
3. `ClockedExec.ExecResult` holds for the batch, shared snapshot and store

This inherits the `TypedExec.atomicWith` bridge: `ExecResult` is equivalent to
`TypedExec.atomicWith (Atomic.ofFun (slotStep now))` by
`execResult_iff_atomicWith` from the typed tranche. -/
theorem wireExecReplay_iff (store₀ : Store) (bytes : Bytes) (n : Nat) (hn : 0 < n)
    (now : UInt64) (replies : List Response) (store₁ : Store) (suffix : Bytes) :
    wireExecReplay store₀ bytes n hn now = some (replies, store₁, suffix) ↔
      WireExecSpec store₀ bytes n now replies store₁ suffix :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire.wireExecReplay_iff
    store₀ bytes n hn now replies store₁ suffix

/-- **Corollary: wire replay implies a single atomic outer EXEC step.**

If `wireExecReplay` succeeds, the decoded FIFO satisfies
`TypedExec.atomicWith (Atomic.ofFun (slotStep now))` with the exact replies
and final store. The commands, their `PrefixSpec` framing and the
`TypedExec.atomicWith` witness are all returned. -/
theorem wireExec_atomicWith {store₀ : Store} {bytes : Bytes} {n : Nat} {hn : 0 < n}
    {now : UInt64} {replies : List Response} {store₁ : Store} {suffix : Bytes}
    (h : wireExecReplay store₀ bytes n hn now = some (replies, store₁, suffix)) :
    ∃ (head : Generated.Command) (tail : List Generated.Command),
      PrefixSpec bytes n (head :: tail) suffix ∧
      TypedExec.atomicWith (Silmaril.Servers.State.Atomic.ofFun (slotStep now)) store₀
        (.exec (head :: tail)) (.exec replies) store₁ :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire.wireExec_atomicWith h

/-- **Corollary: wire replay yields decoded FIFO + legal `BatchResult` with origin recovery.**

If `wireExecReplay` succeeds, the decoded commands form a nonempty FIFO
(`head :: tail`) with:
- A `PrefixSpec` proving the wire framing
- A legal `BatchResult` (sequential replay of `timedStep` with shared snapshot)
- Exact reply extraction (`ops.map resp = replies`)
- Full origin recovery: `originIndex ops i = fifo[i]?` for all `i`

This composes `wireExecReplay_iff` with `originIndex_eq` from the typed tranche. -/
theorem wireExec_fifoOrigin {store₀ : Store} {bytes : Bytes} {n : Nat} {hn : 0 < n}
    {now : UInt64} {replies : List Response} {store₁ : Store} {suffix : Bytes}
    (h : wireExecReplay store₀ bytes n hn now = some (replies, store₁, suffix)) :
    ∃ (head : Generated.Command) (tail : List Generated.Command)
      (ops : List (Silmaril.Servers.State.Op (UInt64 × Generated.Command) Response)),
      PrefixSpec bytes n (head :: tail) suffix ∧
      BatchResult now store₀ ⟨head, tail⟩ ops store₁ ∧
      ops.map Silmaril.Servers.State.Op.resp = replies ∧
      ∀ i, originIndex ops i = (head :: tail)[i]? :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire.wireExec_fifoOrigin h

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire

end
