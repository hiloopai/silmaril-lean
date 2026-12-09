module

public import Silmaril.Servers.Redis.Data.Stream.Defs

/-!
# Generated XADD IDs in Redis OSS 8.12.0

This module extends the explicit-ID stream model with the `XADD key [NOMKSTREAM] *` and
`XADD key [NOMKSTREAM] <ms>-*` forms. Stream values are the same as in `Data.Stream`, and
the commands act on the same store. Every `Data.Stream.Command` runs through
`Data.Stream.step` unchanged.

Redis reads the clock with `commandTimeSnapshot()`. Here each step instead receives an
explicit logical time `now`, which is the millisecond value that call returns. The model
does not constrain it: a clock that stays the same or goes backward is an ordinary input.

Sources (`src/t_stream.c` at 215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2):
* `streamIncrID` (lines 308-322) moves to the next sequence number. When the sequence is
  already at its maximum, it carries into the milliseconds part.
* `streamNextID` (lines 349-358) handles `*`. It uses `(now, 0)` when `now` is greater
  than the last milliseconds part, and otherwise the successor of the last ID.
* `streamAppendItem` (lines 684-717) handles `<ms>-*`. When `ms` equals the last
  milliseconds part, it increments the last sequence and fails once that sequence is at its
  maximum. Otherwise it uses `(ms, 0)`. It then rejects any candidate that is not above
  the last ID.
* `xaddCommand` (lines 2808-2918) checks for `0-0` before looking up the key, and only for
  a fully explicit ID. The lookup reports wrong types and NOMKSTREAM misses. The exhausted
  check runs before appending.

The observation model and assumptions are those of `Data.Stream.execute`. The model leaves
out IDMP, trimming and reference-policy options, and the byte grammar. It does not cover
dispatch, routing, wire replay, MULTI or scripts, where the command time is a shared
snapshot.
-/

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Stream.Generated

/-- The ID argument forms whose ID Redis derives from the stream. Fully explicit IDs stay
`Data.Stream.Command.xadd`. -/
inductive IDSpec where
  /-- `*`: derived from the command time and the last generated ID. -/
  | auto
  /-- `<ms>-*`: the given milliseconds with a derived sequence number. -/
  | milliseconds (ms : UInt64)
  deriving DecidableEq, Repr

/-- Generated-ID XADD, plus every landed explicit-ID stream form. -/
inductive Command where
  | explicit (command : Stream.Command)
  | xadd (key : Key) (id : IDSpec) (fieldValue : Bytes × Bytes)
      (more : List (Bytes × Bytes) := []) (noMkstream : Bool := false)
  deriving DecidableEq, Repr

/-- `streamIncrID` on an ID other than `ID.max`. The C function wraps `ID.max` to `0-0` and
reports an error, but XADD's exhausted check means it never reaches that case. -/
def ID.succ (id : ID) : ID :=
  if id.seq = ID.maxComponent then ⟨id.ms + 1, 0⟩ else ⟨id.ms, id.seq + 1⟩

/-- The candidate ID that Redis compares against the last generated ID. `none` stands for
the `EDOM` that `<ms>-*` reports when the sequence would overflow. -/
def candidate (now : UInt64) (last : ID) : IDSpec → Option ID
  | .auto => some (if last.ms < now then ⟨now, 0⟩ else ID.succ last)
  | .milliseconds ms =>
    if last.ms = ms then
      if last.seq = ID.maxComponent then none else some ⟨ms, last.seq + 1⟩
    else some ⟨ms, 0⟩

/-- The last generated ID of the stream at `key`, which the derived ID must exceed.
For a missing key it is `0-0`, the ID of the stream XADD creates. -/
def lastGenerated (store : Store) (key : Key) : ID :=
  match store key with
  | some (.stream value) => value.lastGenerated
  | _ => .min

/-- Every stream in the store satisfies `Value.Valid`. -/
def StreamsValid (store : Store) : Prop :=
  ∀ key value, store key = some (.stream value) → value.Valid

/-- The XADD handler at logical command time `now`. -/
def execute (now : UInt64) (store : Store) : Command → Except Error (Reply × Store)
  | .explicit command => Stream.execute store command
  | .xadd key spec fieldValue more noMkstream => do
    let old ← getStream store key
    if noMkstream && old.isNone then return (.null, store)
    let stream := old.getD .empty
    if stream.lastGenerated = ID.max then throw .streamIDExhausted
    let some id := candidate now stream.lastGenerated spec | throw .streamIDNotIncreasing
    if !(compare stream.lastGenerated id).isLT then throw .streamIDNotIncreasing
    let entry : Entry := ⟨id, fieldValue, more⟩
    return (id.reply, store.write key (some (.stream (stream.append entry))))

def step (now : UInt64) (store : Store) (command : Command) : Response × Store :=
  match execute now store command with
  | .ok (reply, next) => (.ok reply, next)
  | .error reason => (.error reason, store)

/-- The clock-free handler for `<ms>-*`. Its result is independent of the logical time
argument because the milliseconds form derives its sequence from the supplied milliseconds
and the stream's retained last-generated ID. -/
def millisecondsStep (store : Store) (key : Key) (ms : UInt64) (fieldValue : Bytes × Bytes)
    (more : List (Bytes × Bytes) := []) (noMkstream : Bool := false) : Response × Store :=
  step 0 store (.xadd key (.milliseconds ms) fieldValue more noMkstream)

/-- A step paired with its logical command time. -/
def timedStep (store : Store) (request : UInt64 × Command) : Response × Store :=
  step request.1 store request.2

abbrev run := Redis.runSchedule timedStep

end Silmaril.Servers.Redis.Data.Stream.Generated
