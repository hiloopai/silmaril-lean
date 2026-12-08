module

public import Silmaril.Servers.Redis.StreamArgv.ClockedGenerated.Defs
public import Silmaril.Servers.Redis.WireHistory.Defs

/-!
# Mixed standalone wire profile: clocked generated XADD + clock-free WireHistory

This module defines a mixed standalone wire replay profile that combines
clocked generated XADD (`XADD key (* | <ms>-*) [NOMKSTREAM] field value …`)
with clock-free WireHistory commands (lists, hashes, sets) on a shared store.

## Argv-based routing

Each frame's command family is determined from the actual argv, not from a
caller-supplied tag. `classifyArgv` tries `ClockedGenerated.decode` first;
when that profile does not claim the argv (`none`), it falls back to
`WireHistory.decode`. The schedule supplies only a command-time snapshot
(`UInt64`) per frame — legacy commands ignore the timestamp.

By name disjointness (`dispatch?` returns `none` on the XADD token, and
`ClockedGenerated.decode` returns `none` on list/hash/set tokens), the
two decoders never both claim the same argv.

## Shared store and WRONGTYPE

Both command families operate on the same `Data.Store`. Cross-family
interactions arise naturally:
- `XADD key * f v` creates a stream value at `key`
- `RPUSH key value` on the same `key` returns WRONGTYPE
- `HSET otherkey field value` creates a hash value
- `XADD otherkey * f v` on the same hash key returns WRONGTYPE

## Legacy step: functional deterministic restriction

For the executable replay, the legacy side uses `legacyStep`, which runs
`WireHistory.stepWith limits store request []` with an empty choice list,
then extracts the concrete `Reply` from the `ReplySpec`:

- For `.exact reply`: the reply is returned directly.
- For nondeterministic specs (`.permutation`, `.randomField`, `.sample`):
  extraction returns `none`, halting the replay.

For list commands, `stepWith` always wraps the reply in `exactReply`
(producing `.exact`), so `legacyStep` is total on the entire ListArgv
family. This is the deterministic subset for the iff theorem.

## Deterministic domain and iff

The general forward theorem `wireReplay_forward` connects executable
replay to the relational `MixedTraceSpec` for all legacy command families
(lists, hashes, sets). The legacy step uses the full relational
`Data.AdmissibleHistory.atomic`, which covers nondeterministic commands.

The restricted `ListMixedTraceSpec` replaces the relational legacy step
with the functional `Data.Lists.step` for list commands. A list-only
replay wrapper `listReplay` shares the same `classifyArgv` dispatch but
rejects non-list legacy frames (via `isListRequest`), and runs
`Data.Lists.step` directly for list commands. The unconditional iff:

    `listReplay_iff : listReplay ... = some (...) ↔ ListMixedTraceSpec ...`

uses the same `ListMixedTraceSpec` in both directions. The agreement
theorem `listReplay_agrees` connects `listReplay` back to `wireReplay`:
when `listReplay` succeeds, `wireReplay` succeeds with the same result.

## Scope exclusions

No MULTI/EXEC, no connection machine, no pipeline, no sorted sets or bitmaps
(these are in `SortedSets`, not base `WireHistory`), no trim, no explicit-ID
XADD, no general transaction refactor, no WATCH/DISCARD, no expiry.
Hash and set nondeterministic commands (HGETALL permutation, SPOP choice) are
covered by the general forward relation but not by the restricted iff.
-/

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed

open Silmaril.Servers.Redis (Bytes Key foldName)
open Silmaril.Servers.Redis.Data (Limits Response Store)

/-! ## Argv classifier -/

/-- The result of classifying one argv from the wire. -/
inductive Classified where
  /-- A generated XADD command (bare-* or <ms>-*). -/
  | generated (cmd : Generated.Command)
  /-- A legacy WireHistory command (lists, hashes, sets). -/
  | legacy (request : WireHistory.Request)
  deriving DecidableEq, Repr

/-- Classify an argv by trying `ClockedGenerated.decode` first, falling back
to `WireHistory.decode`. Returns `some` for recognized commands, `none` for
unrecognized or malformed argv.

By name disjointness, the two decoders never both claim the same argv:
`ClockedGenerated.decode` returns `none` on list/hash/set command names, and
`WireHistory.decode` returns `.error .unsupportedCommand` on the XADD name. -/
def classifyArgv (argv : List Bytes) : Option Classified :=
  match StreamArgv.ClockedGenerated.decode argv with
  | some (.ok cmd) => some (.generated cmd)
  | some (.error _) => none
  | none =>
    match WireHistory.decode argv with
    | .ok request => some (.legacy request)
    | .error _ => none

/-! ## Deterministic legacy step -/

/-- Extract a concrete `Reply` from a `Data.Hash.ReplySpec`. Returns `some`
for exact replies and `none` for nondeterministic specs (permutation, random
field, sample). -/
def extractExact : Data.Hash.ReplySpec → Option Reply
  | .exact reply => some reply
  | _ => none

/-- Concretize a `HashArgv.Response` (which carries a `ReplySpec`) into a
`Data.Response` (which carries a plain `Reply`). Returns `none` when the
reply spec is nondeterministic. -/
def concretize : HashArgv.Response → Option Response
  | .error err => some (.error err)
  | .ok spec => (extractExact spec).map .ok

/-- Functional step for a legacy WireHistory command on the deterministic
subset. Uses an empty choice list, extracts the exact reply from the spec.
Returns `none` for nondeterministic commands (HGETALL, HKEYS, HVALS,
HRANDFIELD, SPOP, SRANDMEMBER). Total on all list commands. -/
def legacyStep (limits : Limits) (store : Store) (request : WireHistory.Request) :
    Option (Response × Store) :=
  match WireHistory.stepWith limits store request [] with
  | none => none
  | some (spec, next) => (concretize spec).map (·, next)

/-! ## Mixed frame decoding -/

/-- Decode and step one frame from the wire bytes. Reads one frame via
`Wire.readFrame`, classifies the argv via `classifyArgv`, and executes:

- For a generated XADD: `Generated.step now store cmd`.
- For a legacy command: `legacyStep limits store request`.

The timestamp `now` is used by generated XADD; legacy commands ignore it.
Returns `some (response, nextStore, remainingBytes)` on success, `none` on
any decoding or step failure. -/
def decodeStep (limits : Limits) (now : UInt64) (store : Store) (bytes : Bytes) :
    Option (Response × Store × Bytes) :=
  match Redis.Wire.readFrame bytes with
  | .error _ => none
  | .ok (argv, rest) =>
    match classifyArgv argv with
    | some (.generated cmd) =>
      let (reply, next) := Generated.step now store cmd
      some (reply, next, rest)
    | some (.legacy request) =>
      match legacyStep limits store request with
      | some (reply, next) => some (reply, next, rest)
      | none => none
    | none => none

/-! ## Serial replay -/

/-- Replay a mixed serial log. Each timestamp in the schedule consumes one
frame from the wire bytes. The command family is determined from the argv
(not the schedule). The store is threaded through the entries in order.

Returns `some (responses, finalStore, remainingBytes)` when all frames
decode and step successfully. Returns `none` when any frame fails. -/
def wireReplay (limits : Limits) (store : Store) (bytes : Bytes) :
    List UInt64 → Option (List Response × Store × Bytes)
  | [] => some ([], store, bytes)
  | now :: rest => do
    let (reply, next, suffix) ← decodeStep limits now store bytes
    let (replies, final, remaining) ← wireReplay limits next suffix rest
    return (reply :: replies, final, remaining)

/-! ## List-only restriction -/

/-- Extract the list request from a WireHistory request, returning `none` for
hash/set/counted requests. `WireHistory.ofList` injects via three `.inl`s;
only that path matches. -/
def isListRequest : WireHistory.Request → Option Data.Lists.Request
  | .inl (.inl (.inl request)) => some request
  | _ => none

/-- List-only decode step. Same `classifyArgv` dispatch as `decodeStep`, but
rejects non-list legacy frames. For list commands, uses `Data.Lists.step`
directly (functional, always total on list requests). -/
def listDecodeStep (limits : Limits) (now : UInt64) (store : Store) (bytes : Bytes) :
    Option (Response × Store × Bytes) :=
  match Redis.Wire.readFrame bytes with
  | .error _ => none
  | .ok (argv, rest) =>
    match classifyArgv argv with
    | some (.generated cmd) =>
      let (reply, next) := Generated.step now store cmd
      some (reply, next, rest)
    | some (.legacy request) =>
      match isListRequest request with
      | some listReq =>
        let (reply, next) := Data.Lists.step limits store listReq
        some (reply, next, rest)
      | none => none
    | none => none

/-- List-only replay. Same structure as `wireReplay`, but uses `listDecodeStep`
which rejects non-list legacy frames. When `listReplay` succeeds, every legacy
frame was a list command and was stepped functionally via `Data.Lists.step`.

The unconditional iff `listReplay_iff` connects this to `ListMixedTraceSpec`;
the agreement `listReplay_agrees` shows success implies `wireReplay` succeeds
with the same result. -/
def listReplay (limits : Limits) (store : Store) (bytes : Bytes) :
    List UInt64 → Option (List Response × Store × Bytes)
  | [] => some ([], store, bytes)
  | now :: rest => do
    let (reply, next, suffix) ← listDecodeStep limits now store bytes
    let (replies, final, remaining) ← listReplay limits next suffix rest
    return (reply :: replies, final, remaining)

/-! ## Relational specification (general) -/

/-- The relational specification for a mixed serial trace.

`MixedTraceSpec` holds when the wire bytes contain exactly one frame per
timestamp, each classified and stepped from the argv, with the store
threaded through. Generated XADD steps carry exact functional equality;
legacy steps carry the full relational `Data.AdmissibleHistory.atomic`. -/
inductive MixedTraceSpec (limits : Limits) :
    Store → Bytes → List UInt64 → List Response → Store → Bytes → Prop where
  /-- Empty schedule: the initial store and bytes are the final ones. -/
  | nil (store : Store) (bytes : Bytes) :
      MixedTraceSpec limits store bytes [] [] store bytes
  /-- Generated XADD frame consumed, then the rest of the schedule. -/
  | xadd {store bytes rest now cmd reply next timestamps replies final remaining} :
      (∃ wire argv, Redis.Wire.Frame wire argv ∧ bytes = wire ++ rest ∧
        StreamArgv.ClockedGenerated.decode argv = some (.ok cmd)) →
      Generated.step now store cmd = (reply, next) →
      MixedTraceSpec limits next rest timestamps replies final remaining →
      MixedTraceSpec limits store bytes (now :: timestamps) (reply :: replies) final remaining
  /-- Legacy WireHistory frame consumed, then the rest of the schedule. -/
  | legacy {store bytes rest now request reply next timestamps replies final remaining} :
      (∃ wire argv, Redis.Wire.Frame wire argv ∧ bytes = wire ++ rest ∧
        StreamArgv.ClockedGenerated.decode argv = none ∧
        WireHistory.decode argv = .ok request) →
      Data.AdmissibleHistory.atomic limits store request reply next →
      MixedTraceSpec limits next rest timestamps replies final remaining →
      MixedTraceSpec limits store bytes (now :: timestamps) (reply :: replies) final remaining

/-! ## Restricted relational specification (ListArgv deterministic subset) -/

/-- The restricted relational specification for a mixed serial trace where every
legacy frame is a list command. On this subset, the executable and relational
specifications agree exactly (iff).

The `.list` constructor uses `Data.Lists.step` (functional, always exact)
instead of the relational `Data.AdmissibleHistory.atomic`. The `.xadd`
constructor is unchanged (generated XADD is always functional). -/
inductive ListMixedTraceSpec (limits : Limits) :
    Store → Bytes → List UInt64 → List Response → Store → Bytes → Prop where
  /-- Empty schedule: the initial store and bytes are the final ones. -/
  | nil (store : Store) (bytes : Bytes) :
      ListMixedTraceSpec limits store bytes [] [] store bytes
  /-- Generated XADD frame consumed, then the rest of the schedule. -/
  | xadd {store bytes rest now cmd reply next timestamps replies final remaining} :
      (∃ wire argv, Redis.Wire.Frame wire argv ∧ bytes = wire ++ rest ∧
        StreamArgv.ClockedGenerated.decode argv = some (.ok cmd)) →
      Generated.step now store cmd = (reply, next) →
      ListMixedTraceSpec limits next rest timestamps replies final remaining →
      ListMixedTraceSpec limits store bytes (now :: timestamps) (reply :: replies) final remaining
  /-- List command frame consumed, then the rest of the schedule.
  The step is functional (`Data.Lists.step`, not the relational `atomic`).
  Name disjointness guarantees the XADD decoder does not claim list command
  names (derived via `decode_disjoint` in the proof module). -/
  | list {store bytes rest listReq reply next now timestamps replies final remaining} :
      (∃ wire argv, Redis.Wire.Frame wire argv ∧ bytes = wire ++ rest ∧
        WireHistory.decode argv = .ok (WireHistory.ofList listReq)) →
      Data.Lists.step limits store listReq = (reply, next) →
      ListMixedTraceSpec limits next rest timestamps replies final remaining →
      ListMixedTraceSpec limits store bytes (now :: timestamps) (reply :: replies) final remaining

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed

end
