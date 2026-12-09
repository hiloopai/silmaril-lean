module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Defs
public import Silmaril.Servers.Redis.StreamArgv.Defs
public import Silmaril.Servers.Redis.Wire.Defs

/-!
# Clock-aware standalone wire profile for XADD with generated IDs

This module defines a standalone wire profile for
`XADD key [NOMKSTREAM] (* | <ms>-*) field value …`.
It is an independently named profile that outputs `Data.Stream.Generated.Command`, which
requires pairing with an explicit command-time snapshot at scheduled execution via
`Data.Stream.Generated.timedStep`.

The profile is narrow: it admits only canonical XADD with `*` or `<ms>-*` ID tokens, plus
optional `NOMKSTREAM` before the ID token. It does not admit explicit IDs, trim options,
or other command families. For admitted forms, `Generated.timedStep` determines the
semantics.

The `*` form is **clock-sensitive**: its derived ID depends on the command-time snapshot
paired at execution. The `<ms>-*` form is clock-insensitive: its derived ID depends only
on the supplied milliseconds and the stream's retained last-generated ID, not on the
snapshot.

## Schedule cut

The profile does not equate client input order with execution order. The schedule
(occurrence identities and execution order) is externally supplied via the `SnapshotTrace`
pairing. The decode and schedule operations are separated: this module decodes only.
Scheduling and replay use the landed `ClockedReplay.replayTrace` from
`Data.Stream.Generated.ClockedReplay.Defs`.

The replay uses a predefined serial order where decoded command `i` uses timestamp `i`.
Two clients with independent commands that observe different orders are outside this
serial schedule; a tested mismatch boundary is provided in the Checks module.
-/

@[expose] public section

namespace Silmaril.Servers.Redis.StreamArgv.ClockedGenerated

open ListArgv (Keyword ascii)

/-- Whether the token is a bare `*` for auto-generated IDs. -/
def auto? (word : Bytes) : Bool := word == [0x2a]

/-- Parse the ID spec from the token. Returns the `IDSpec` if recognized:
`some .auto` for `*`, `some (.milliseconds ms)` for `<ms>-*`, and `none` otherwise.
Explicit IDs, sentinels and other tokens are not recognized. -/
def idSpec? (token : Bytes) : Option Data.Stream.Generated.IDSpec :=
  if auto? token then some .auto
  else (StreamArgv.Generated.milliseconds? token).map .milliseconds

/-- Read the entry fields from the payload after the ID token.
Shared implementation with `StreamArgv.Generated.readEntry`. -/
def readEntry := StreamArgv.Generated.readEntry

/-- Decode the XADD arguments (after the command name) to a `Generated.Command`.

Returns `none` to indicate this profile does not claim the argv — the ID-position token is
neither `*` nor `<ms>-*`. Returns `some (.error e)` for claimed-but-malformed argv (wrong
arity, odd field/value tail, entry too large). Returns `some (.ok cmd)` for a valid
generated XADD command.

The function checks `NOMKSTREAM` case-insensitively in the modifier position. When
`NOMKSTREAM` is present, the ID-spec token is the next argument. When it is absent, the
second argument (after the key) is the ID-spec token. -/
def decodeArgs : List Bytes → Option (Except Error Data.Stream.Generated.Command)
  | key :: token :: payload =>
    if Keyword token "NOMKSTREAM" then
      match payload with
      | token' :: payload' =>
        match idSpec? token' with
        | some spec => some do
            let (field, value, more) ← readEntry payload'
            return .xadd key spec (field, value) more true
        | none => none
      | _ => none
    else
      match idSpec? token with
      | some spec => some do
          let (field, value, more) ← readEntry payload
          return .xadd key spec (field, value) more false
      | none => none
  | _ => none

/-- Top-level decoder. Returns `none` when the argv does not begin with an XADD command
name recognized by this profile. Returns `some` when the XADD name matches and the
profile claims the argv. -/
def decode (argv : List Bytes) : Option (Except Error Data.Stream.Generated.Command) :=
  match argv with
  | word :: args =>
    if foldName word = Name.xadd.token then decodeArgs args else none
  | _ => none

/-- The grammar for the clocked generated profile. This relates an XADD argv tail (after
the command name) to a `Data.Stream.Generated.Command`.

The two constructors correspond to the bare and `NOMKSTREAM`-prefixed forms. The `idSpec?`
hypothesis captures both `*` and `<ms>-*` in one predicate; the spec value determines
which. -/
inductive Spec : List Bytes → Data.Stream.Generated.Command → Prop where
  /-- Bare form: `key (* | <ms>-*) field value [field value …]` -/
  | bare {key token field value rest spec fields} :
      ¬Keyword token "NOMKSTREAM" → idSpec? token = some spec →
      StringArgv.Grammar.Pairs rest fields →
      payloadSize (field :: value :: rest) ≤ maxEntryBytes →
      Spec (key :: token :: field :: value :: rest)
        (.xadd key spec (field, value) fields false)
  /-- NOMKSTREAM form: `key NOMKSTREAM (* | <ms>-*) field value [field value …]` -/
  | nomkstream {key modifier token field value rest spec fields} :
      Keyword modifier "NOMKSTREAM" → idSpec? token = some spec →
      StringArgv.Grammar.Pairs rest fields →
      payloadSize (field :: value :: rest) ≤ maxEntryBytes →
      Spec (key :: modifier :: token :: field :: value :: rest)
        (.xadd key spec (field, value) fields true)

/-! ## Wire replay: frame → decode → timestamp pairing → typed replay

The wire replay composes `Wire.readFrame` (framing), `decode` (argv → command),
explicit timestamp pairing, and `ClockedReplay.replayTrace` (typed execution).
This is a standalone generated-only replay that uses a predefined serial order:
decoded command `i` pairs with timestamp `i`. The count must match; a mismatch
between the number of frames and the number of timestamps is rejected. -/

/-- Decode one frame with exact remainder. Reads one frame via `Wire.readFrame`,
then applies the top-level `decode` to the resulting argv.

Returns:
- `.error reason` when framing fails (incomplete or invalid wire bytes)
- `.ok (none, rest)` when the argv is not claimed by this profile (not XADD with
  generated ID)
- `.ok (some (.error e), rest)` when the profile claims the argv but it is
  malformed (wrong arity, odd tail, etc.)
- `.ok (some (.ok cmd), rest)` when decoding succeeds

The remainder `rest` is the exact suffix after the consumed frame, present in all
non-framing-error cases. On argument failure, the remainder is the suffix after
the frame that was claimed but rejected. -/
def decodeFrame (bytes : Bytes) :
    Except Resp.FramingError (Option (Except Error Data.Stream.Generated.Command) × Bytes) :=
  match Wire.readFrame bytes with
  | .error reason => .error reason
  | .ok (argv, rest) => .ok (decode argv, rest)

/-- Decode a serial log of exactly `n` frames, collecting accepted commands.

Returns `some (commands, suffix)` when all `n` frames decode successfully to
accepted XADD commands. Returns `none` when any frame has a framing error, is
not claimed by this profile, or has an argument error. The suffix is the exact
bytes remaining after the last consumed frame.

The predefined serial order means command `i` in the output list corresponds to
frame `i` in the wire input. -/
def decodeLog : Bytes → Nat → Option (List Data.Stream.Generated.Command × Bytes)
  | bytes, 0 => some ([], bytes)
  | bytes, n + 1 => do
    let .ok (some (.ok cmd), rest) := decodeFrame bytes | none
    let (cmds, suffix) ← decodeLog rest n
    return (cmd :: cmds, suffix)

/-- Full wire replay: decode serial log, pair with timestamps, run typed replay.

Given an initial store, wire bytes, and a list of timestamps (one per expected
command, in execution order), this function:
1. Decodes exactly `timestamps.length` frames from `bytes`
2. Pairs decoded command `i` with timestamp `i` to form a `SnapshotTrace`
3. Runs `ClockedReplay.replayTrace` on the trace
4. Returns the response list, the final store, and the remaining wire bytes

Returns `none` when decoding fails (framing error, unclaimed frame, argument
error, or count mismatch — fewer frames than timestamps). The timestamp/command
count is enforced by `decodeLog` using `timestamps.length`. -/
def wireReplay (store : Data.Store) (bytes : Bytes) (timestamps : List UInt64) :
    Option (List Data.Response × Data.Store × Bytes) := do
  let (commands, suffix) ← decodeLog bytes timestamps.length
  let trace : Data.Stream.Generated.ClockedReplay.SnapshotTrace := timestamps.zip commands
  let (ops, finalStore) := Data.Stream.Generated.ClockedReplay.replayTrace store trace
  return (ops.map State.Op.resp, finalStore, suffix)

/-! ## Relational specification for serial log decoding

`DecodeLogSpec bytes n cmds suffix` holds when `bytes` contains exactly `n` consecutive
wire frames, each decoding to an accepted XADD command via `Wire.Frame` and `decode`,
leaving `suffix` as the exact remaining bytes. This is the relational counterpart of the
executable `decodeLog`. -/

/-- Relational specification for successful serial log decoding.

Each constructor corresponds to one frame boundary:
- `nil`: zero frames requested; the entire input is the suffix.
- `cons`: one wire frame is consumed (via `Wire.Frame`), its argv decodes to a command
  (via `decode`), and the remaining bytes decode the rest of the log.

The constructors use `Wire.Frame` (the wire framing grammar) and `decode` (which
internally uses `Spec` via `decode_full_iff`). -/
inductive DecodeLogSpec : Bytes → Nat → List Data.Stream.Generated.Command → Bytes → Prop
  | nil (bytes : Bytes) : DecodeLogSpec bytes 0 [] bytes
  | cons {bytes wire argv rest cmd cmds suffix : _} {n : Nat} :
      Wire.Frame wire argv → bytes = wire ++ rest →
      decode argv = some (.ok cmd) →
      DecodeLogSpec rest n cmds suffix →
      DecodeLogSpec bytes (n + 1) (cmd :: cmds) suffix

end Silmaril.Servers.Redis.StreamArgv.ClockedGenerated
