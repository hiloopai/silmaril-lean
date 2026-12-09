module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Defs
public import Silmaril.Servers.Redis.StreamArgv.ClockedGenerated.Defs

/-!
# Generated-XADD-only clean transaction wire replay

This module defines a narrow wire replay profile for a clean MULTI/EXEC
transaction containing only generated-XADD commands (`XADD key (* | <ms>-*)
[NOMKSTREAM] field value …`). It decodes the wire bytes in both inline and
RESP2 encodings, then feeds the decoded FIFO to `ClockedExec.execBatch` with
one explicitly supplied `UInt64` command-time snapshot.

## Wire grammar accepted

A **clean transaction prefix** in this profile is:
1. One MULTI frame (inline `MULTI\r\n` or RESP2 `*1\r\n$5\r\nMULTI\r\n`)
2. One or more generated-XADD frames, each decoded by
   `StreamArgv.ClockedGenerated.decode`
3. One EXEC frame (inline `EXEC\r\n` or RESP2 `*1\r\n$4\r\nEXEC\r\n`)

followed by an arbitrary suffix. Both inline and RESP2 frames are accepted
anywhere in the prefix, using the existing `Wire.readFrame` reader.

## Semantic model

The decoded FIFO forms a `ClockedExec.Batch` (nonempty by construction).
Execution uses `ClockedExec.execBatch now store batch`, which replicates the
supplied `now` to every FIFO slot. The API returns:

- Slot replies: EXEC's inner reply array
- Final store after the last FIFO slot
- Unconsumed wire suffix

The `ClockedExec.ExecResult` iff `TypedExec.atomicWith` bridge from the typed
tranche is reused: the wire replay inherits the proof that the FIFO is a single
atomic outer EXEC step.

## Reply API — slot replies vs wire envelope

A Redis client observing a MULTI/EXEC transaction on the wire sees the full
**frame envelope**: MULTI → `+OK`, each queued command → `+QUEUED`, EXEC →
`*N\r\n` array containing the N per-slot replies. This module does **not**
model the envelope. `wireExecReplay` returns only the **EXEC inner slot
replies** — the list of per-command `Response` values from
`ClockedExec.execBatch`, which correspond to the N elements inside the EXEC
array reply. The `+OK`, `+QUEUED`, and `*N\r\n` framing is a standard Redis
protocol concern orthogonal to the semantic model here.

## Positive n guard

`wireExecReplay` requires a proof `0 < n` (at least one queued XADD command).
The `n` parameter must exactly match the number of generated-XADD frames
between MULTI and EXEC: fewer frames than `n` (EXEC arrives early) or more
frames than `n` (extra XADD where EXEC is expected) both cause decoding to
fail and return `none`.

## Scope exclusions

No WATCH, DISCARD, dirty transactions, expiry, full connection machine, trim,
explicit-ID XADD, non-XADD queued commands, or architecture rewrite.

Sources (pinned at 215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2):
* `processInlineBuffer` / `processMultibulkBuffer` for inline/RESP2 framing
* `execCommand` (src/multi.c lines 127–257): FIFO iteration
* `streamNextID` (src/t_stream.c lines 349–358): reads `commandTimeSnapshot()`
-/

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire

open Silmaril.Servers.Redis (Bytes foldName)
open Silmaril.Servers.Redis.ListArgv (ascii)

/-! ## Control frame recognition -/

/-- Whether the argv is a bare MULTI command (single-word, case-insensitive). -/
def isMulti (argv : List Bytes) : Bool :=
  match argv with
  | [word] => foldName word == ascii "MULTI"
  | _ => false

/-- Whether the argv is a bare EXEC command (single-word, case-insensitive). -/
def isExec (argv : List Bytes) : Bool :=
  match argv with
  | [word] => foldName word == ascii "EXEC"
  | _ => false

/-! ## Clean transaction prefix decoder -/

/-- Read and consume one MULTI frame from wire bytes. Returns the suffix after
the MULTI frame, or `none` if the first frame is not a bare MULTI. -/
def readMulti (bytes : Bytes) : Option Bytes :=
  match Redis.Wire.readFrame bytes with
  | .ok (argv, rest) => if isMulti argv then some rest else none
  | .error _ => none

/-- Read one EXEC frame from wire bytes. Returns the suffix, or `none` if the
first frame is not a bare EXEC. -/
def readExec (bytes : Bytes) : Option Bytes :=
  match Redis.Wire.readFrame bytes with
  | .ok (argv, rest) => if isExec argv then some rest else none
  | .error _ => none

/-- Decode a clean transaction prefix: MULTI + N generated-XADD frames + EXEC.
Returns the list of decoded commands and the suffix after EXEC.

The count `n` is the number of XADD frames expected between MULTI and EXEC.
Each XADD frame is decoded by `StreamArgv.ClockedGenerated.decode`. -/
def decodePrefix (bytes : Bytes) (n : Nat) :
    Option (List Generated.Command × Bytes) := do
  let afterMulti ← readMulti bytes
  let (commands, afterQueue) ← StreamArgv.ClockedGenerated.decodeLog afterMulti n
  let afterExec ← readExec afterQueue
  return (commands, afterExec)

/-- Convert a nonempty list to a `Batch`. -/
def toBatch : (cmds : List Generated.Command) → cmds ≠ [] → Batch
  | head :: tail, _ => ⟨head, tail⟩

/-! ## Wire replay -/

/-- Full wire replay: decode clean transaction prefix, execute with shared snapshot.

Given wire bytes, the number of queued XADD commands `n` (must be positive:
the caller supplies a proof `hn : 0 < n`), a shared command-time snapshot
`now`, and an initial store, this function:
1. Decodes the MULTI + exactly N XADD frames + EXEC prefix
2. Forms a `Batch` from the decoded commands (nonempty since `n ≥ 1`)
3. Runs `ClockedExec.execBatch now store batch`
4. Returns the **EXEC inner slot replies** (not the +OK/+QUEUED/array
   envelope), the final store, and the remaining wire bytes

Returns `none` when the prefix does not parse: bad MULTI, bad XADD frames,
bad EXEC, mismatched `n` (EXEC early or extra XADD where EXEC expected), or
any non-generated-XADD command in the FIFO position. -/
def wireExecReplay (store : Store) (bytes : Bytes) (n : Nat) (_hn : 0 < n) (now : UInt64) :
    Option (List Response × Store × Bytes) := do
  let (commands, suffix) ← decodePrefix bytes n
  -- commands.length = n ≥ 1 by decodeLog invariant, so the list is nonempty
  match commands with
  | [] => none  -- cannot happen when n > 0 and decodePrefix succeeds, but needed for totality
  | head :: tail =>
    let batch : Batch := ⟨head, tail⟩
    let (replies, finalStore) := execBatch now store batch
    return (replies, finalStore, suffix)

/-! ## Relational specification -/

/-- The relational framing grammar for the MULTI frame. -/
def MultiFrame (wire : Bytes) : Prop :=
  ∃ argv, Redis.Wire.Frame wire argv ∧ isMulti argv = true

/-- The relational framing grammar for the EXEC frame. -/
def ExecFrame (wire : Bytes) : Prop :=
  ∃ argv, Redis.Wire.Frame wire argv ∧ isExec argv = true

/-- The relational specification for a clean transaction prefix.

A `PrefixSpec` holds when:
1. The wire bytes begin with a MULTI frame
2. Followed by `n` consecutive generated-XADD frames (each via
   `StreamArgv.ClockedGenerated.DecodeLogSpec`)
3. Followed by an EXEC frame
4. The remaining bytes are `suffix` -/
def PrefixSpec (bytes : Bytes) (n : Nat) (commands : List Generated.Command)
    (suffix : Bytes) : Prop :=
  ∃ multiWire afterMulti execWire afterQueue,
    MultiFrame multiWire ∧
    bytes = multiWire ++ afterMulti ∧
    StreamArgv.ClockedGenerated.DecodeLogSpec afterMulti n commands afterQueue ∧
    ExecFrame execWire ∧
    afterQueue = execWire ++ suffix

/-- End-to-end wire EXEC replay specification.

`WireExecSpec` holds when the prefix parses, the decoded FIFO forms a nonempty
batch, and `ClockedExec.ExecResult` holds for the batch, replies, and final
store. This inherits the `TypedExec.atomicWith` bridge from the typed tranche. -/
def WireExecSpec (store₀ : Store) (bytes : Bytes) (n : Nat)
    (now : UInt64) (replies : List Response) (store₁ : Store) (suffix : Bytes) : Prop :=
  ∃ (head : Generated.Command) (tail : List Generated.Command),
    PrefixSpec bytes n (head :: tail) suffix ∧
    (head :: tail).length = n ∧
    ExecResult now store₀ ⟨head, tail⟩ replies store₁

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire

end
