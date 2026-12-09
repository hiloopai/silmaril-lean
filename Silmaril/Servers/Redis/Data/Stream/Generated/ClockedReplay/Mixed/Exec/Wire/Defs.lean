module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Thms
public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire.Defs

/-!
# Mixed EXEC wire replay: clean MULTI/EXEC with XADD + nonblocking list commands

This module defines a narrow wire replay profile for a clean MULTI/EXEC
transaction containing a mix of generated-XADD commands and nonblocking list
commands. It decodes the wire bytes in both inline and RESP2 encodings, then
feeds the decoded FIFO to `mixedExecBatch` from #9710 with one explicitly
supplied `UInt64` command-time snapshot.

## Wire grammar accepted

A **clean mixed transaction prefix** in this profile is:
1. One bare MULTI frame (inline `MULTI\r\n` or RESP2 `*1\r\n$5\r\nMULTI\r\n`)
2. A supplied positive number `n` of eligible command frames, each either:
   - A generated-XADD frame (`XADD key [NOMKSTREAM] (* | <ms>-*) field value …`)
     decoded by `StreamArgv.ClockedGenerated.decode`
   - A nonblocking list command (`RPUSH`, `LPUSH`, `LLEN`, `LINDEX`, …) decoded
     by `WireHistory.decode` and admitted via `isListRequest`
3. One bare EXEC frame (inline `EXEC\r\n` or RESP2 `*1\r\n$4\r\nEXEC\r\n`)

followed by an arbitrary suffix. Both inline and RESP2 frames are accepted
anywhere in the prefix, using the existing `Wire.readFrame` reader.

## Frame classification

Each FIFO slot is classified from its wire argv via `classifyArgv` (#9039) and
`isListRequest` (#9039). The three-way dispatch on `ClockedGenerated.decode`:

- `some (.ok cmd)`: the argv is a well-formed generated XADD → `.generated cmd`
- `some (.error _)`: the argv claimed to be XADD but is malformed → rejected
  (`none`); no fallback to `WireHistory.decode`
- `none`: the command name is not XADD → `WireHistory.decode` is tried, and
  `isListRequest` restricts the result to the nonblocking list family

Non-list legacy commands (hashes, sets, sorted sets) are rejected.

## Semantic model

The decoded FIFO forms a `Batch` from #9710 (nonempty since `n ≥ 1`).
Execution uses `mixedExecBatch limits now store batch`, which replicates the
supplied `now` to every FIFO slot. The API returns:

- Slot replies: EXEC's inner reply array (not the +OK/+QUEUED/array envelope)
- Final store after the last FIFO slot
- Unconsumed wire suffix

## Exact equivalence

`wireMixedExecReplay_iff` is the full biconditional: the executable wire replay
succeeds with given replies, final store and suffix iff the relational
`WireMixedExecSpec` holds. The relational spec reuses `FramedSlots` from #9710
for the slot framing and `BatchResult` for the sequential execution.
`wireMixedExec_atomicWith` lifts this to `TypedExec.atomicWith` via
`atomicWith_iff_mixedExecBatch` from #9710.

## Positive n guard

`wireMixedExecReplay` requires a proof `0 < n` (at least one queued command).
The `n` parameter must exactly match the number of eligible frames between
MULTI and EXEC: fewer frames than `n` (EXEC arrives early) or more frames than
`n` (extra command where EXEC is expected) both cause decoding to fail and
return `none`.

## Scope exclusions

- General dirty queues (rejected MULTI commands, queue errors)
- WATCH/DISCARD/dirty CAS
- Full connection machinery (multi-client, pipeline)
- Expiry integration
- Hash, set, sorted set, bitmap, keyspace, foundation string commands in slots
- Nondeterministic commands (HGETALL permutation, SPOP choice)
- Wire reply envelope (+OK, +QUEUED, *N framing)
- Narrative documentation (Neon follow-up)

Sources (pinned at 215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2):
* `processInlineBuffer` / `processMultibulkBuffer` for inline/RESP2 framing
* `execCommand` (src/multi.c lines 127–257): FIFO iteration
* `streamNextID` (src/t_stream.c lines 349–358): reads `commandTimeSnapshot()`
* List handlers (src/t_list.c): RPUSH, LPUSH, LLEN, etc. — type check rejects
  non-list values with WRONGTYPE, leaving store unchanged
-/

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Wire

open Silmaril.Servers.Redis (Bytes)
open Silmaril.Servers.Redis.Data (Limits Response Store)
open Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire
  (readMulti readExec MultiFrame ExecFrame)
open Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed
  (classifyArgv Classified isListRequest)

/-! ## Mixed frame decoder -/

/-- Decode one eligible mixed frame from wire bytes. Reads one frame via
`Wire.readFrame`, classifies the argv via `classifyArgv` (#9039), and admits:

- Generated XADD: `classifyArgv` returns `.generated cmd`
- Nonblocking list command: `classifyArgv` returns `.legacy request` and
  `isListRequest` extracts the `Data.Lists.Request`
- All other commands (hashes, sets, unrecognized): rejected (`none`)

Returns `some (slot, remainingBytes)` on success, `none` on failure. -/
def decodeMixedFrame (bytes : Bytes) : Option (MixedSlot × Bytes) :=
  match Redis.Wire.readFrame bytes with
  | .error _ => none
  | .ok (argv, rest) =>
    match classifyArgv argv with
    | some (.generated cmd) => some (.generated cmd, rest)
    | some (.legacy request) =>
      match isListRequest request with
      | some listReq => some (.list listReq, rest)
      | none => none
    | none => none

/-! ## Mixed log decoder -/

/-- Decode exactly `n` eligible mixed frames from the wire bytes.
Returns the list of `MixedSlot`s and the remaining bytes, or `none` if any
frame fails to decode or is not eligible.

The resulting list always has exactly `n` elements (see `decodeMixedLog_length`
in Thms). -/
def decodeMixedLog (bytes : Bytes) : Nat → Option (List MixedSlot × Bytes)
  | 0 => some ([], bytes)
  | n + 1 => do
    let (slot, rest) ← decodeMixedFrame bytes
    let (slots, suffix) ← decodeMixedLog rest n
    return (slot :: slots, suffix)

/-! ## Clean mixed transaction prefix decoder -/

/-- Decode a clean mixed transaction prefix: bare MULTI + `n` eligible frames
+ bare EXEC. Returns the list of decoded mixed slots and the suffix after EXEC.

Reuses `readMulti` and `readExec` from `ClockedExec.Wire` for the control
frames. The count `n` must exactly match the number of eligible frames between
MULTI and EXEC. -/
def decodeMixedPrefix (bytes : Bytes) (n : Nat) :
    Option (List MixedSlot × Bytes) := do
  let afterMulti ← readMulti bytes
  let (slots, afterQueue) ← decodeMixedLog afterMulti n
  let afterExec ← readExec afterQueue
  return (slots, afterExec)

/-! ## Wire mixed exec replay -/

/-- Full wire replay: decode clean mixed transaction prefix, execute with shared
snapshot.

Given wire bytes, the number of queued commands `n` (must be positive: the
caller supplies a proof `hn : 0 < n`), limits, a shared command-time snapshot
`now`, and an initial store, this function:
1. Decodes the MULTI + exactly N eligible frames + EXEC prefix
2. Forms a `Batch` from the decoded mixed slots (nonempty since `n ≥ 1`)
3. Runs `mixedExecBatch limits now store batch` from #9710
4. Returns the **EXEC inner slot replies** (not the +OK/+QUEUED/array
   envelope), the final store, and the remaining wire bytes

Returns `none` when the prefix does not parse: bad MULTI, bad EXEC, non-eligible
command in a FIFO position, mismatched `n`, or any decoding failure. -/
def wireMixedExecReplay (limits : Limits) (store : Store) (bytes : Bytes)
    (n : Nat) (_hn : 0 < n) (now : UInt64) :
    Option (List Response × Store × Bytes) := do
  let (slots, suffix) ← decodeMixedPrefix bytes n
  match slots with
  | [] => none
  | head :: tail =>
    let batch : Batch := ⟨head, tail⟩
    let (replies, finalStore) := mixedExecBatch limits now store batch
    return (replies, finalStore, suffix)

/-! ## Relational specifications -/

/-- The relational specification for a clean mixed transaction prefix.

A `MixedPrefixSpec` holds when:
1. The wire bytes begin with a MULTI frame (`MultiFrame`)
2. Followed by `n` consecutive eligible frames witnessed by `FramedSlots`
   from #9710 (each classified by `classifyArgv` to a generated XADD or
   nonblocking list command)
3. Followed by an EXEC frame (`ExecFrame`)
4. The remaining bytes are `suffix`

The slot framing reuses the existing `FramedSlots` inductive, which carries
the per-slot wire frame and classification witness. -/
def MixedPrefixSpec (bytes : Bytes) (n : Nat) (slots : List MixedSlot)
    (suffix : Bytes) : Prop :=
  ∃ multiWire afterMulti execWire afterQueue,
    MultiFrame multiWire ∧
    bytes = multiWire ++ afterMulti ∧
    FramedSlots afterMulti slots afterQueue ∧
    slots.length = n ∧
    ExecFrame execWire ∧
    afterQueue = execWire ++ suffix

/-- End-to-end wire mixed EXEC replay specification.

`WireMixedExecSpec` holds when the prefix parses to a nonempty list of mixed
slots, and `BatchResult` from #9710 holds for the batch, replies, and final
store. This inherits the `TypedExec.atomicWith` bridge via
`atomicWith_iff_mixedExecBatch`. -/
def WireMixedExecSpec (limits : Limits) (store₀ : Store) (bytes : Bytes) (n : Nat)
    (now : UInt64) (replies : List Response) (store₁ : Store) (suffix : Bytes) : Prop :=
  ∃ (head : MixedSlot) (tail : List MixedSlot),
    MixedPrefixSpec bytes n (head :: tail) suffix ∧
    BatchResult limits now store₀ ⟨head, tail⟩ replies store₁

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Wire

end
