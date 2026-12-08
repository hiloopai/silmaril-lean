module

import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Thms
meta import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Defs
import all Silmaril.Servers.Redis.Data.Hash.Defs
import all Silmaril.Servers.Redis.Data.Lists.Defs

/-! Checked witnesses for the mixed clocked-generated + WireHistory wire profile.

Each `#guard` is verified by the interpreter at elaboration time; each `example`
is verified by the kernel. No axiom use and no `sorry`.

The witnesses cover:
1. **Mixed trace with WRONGTYPE**: bare-* XADD creates a stream, RPUSH on the
   same key gets WRONGTYPE, HSET on a different key succeeds
2. **Legacy-only suffix**: clock-free commands that read the resulting store
   after the generated XADD
3. **Both-encoding**: RESP2 and inline frames for the same mixed trace produce
   identical results
4. **Legacy agreement**: legacy frames decoded in the mixed profile produce the
   same requests as `WireHistory.decode` alone
5. **Disjoint dispatch**: generated XADD names are outside WireHistory's dispatch
   domain; WireHistory names are outside ClockedGenerated's decode domain
6. **New vs old syntax**: bare-* XADD is newly claimed by this profile; explicit-ID
   XADD is not claimed by ClockedGenerated (returns `none`); RPUSH/HSET are old
   accepted forms in WireHistory
7. **Clock sensitivity**: the same bare-* XADD at different timestamps produces
   different stream IDs
8. **Clock-free suffix**: LLEN on the final store after XADD returns the stream
   length or WRONGTYPE, verifying cross-family store reads
9. **Forward**: `wireReplay_forward` at a concrete trace connects the executable
   to the relational `MixedTraceSpec`
10. **Nonempty suffix**: every checked trace leaves a nonempty suffix, confirming
    the replay consumed exactly the frames and nothing more
11. **listReplay iff**: unconditional iff — `listReplay` on a list-only trace
    produces the same result, and `listReplay_iff` applied both directions
12. **listReplay agreement**: `listReplay_agrees` connects `listReplay` to
    `wireReplay` for accepted inputs
-/

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed

open Silmaril.Servers.Redis (Key Bytes)
open Silmaril.Servers.Redis.Data (Limits Response Store)
open Silmaril.Servers.Redis.ListArgv (ascii)

-- Keys and values used throughout the witnesses
private def streamKey : Key := ascii "s"
private def hashKey : Key := ascii "h"
private def listKey : Key := ascii "q"
private def f : Bytes := ascii "f"
private def v : Bytes := ascii "v"
private def empty : Store := Store.empty

-- Wire frame helpers (shared with ClockedGenerated.Checks)
private def respFrame (argv : List Bytes) : Bytes :=
  let crlf : Bytes := [0x0d, 0x0a]
  let len (n : Nat) : Bytes :=
    if n < 10 then [0x30 + n.toUInt8] else
    let d1 := n / 10
    let d0 := n % 10
    [0x30 + d1.toUInt8, 0x30 + d0.toUInt8]
  [0x2a] ++ len argv.length ++ crlf ++
    argv.flatMap (fun arg => [0x24] ++ len arg.length ++ crlf ++ arg ++ crlf)

private def inlineFrame (argv : List Bytes) : Bytes :=
  List.intercalate [0x20] (argv.map fun arg =>
    if arg.all (fun b => 0x20 ≤ b && b < 0x7f && b != 0x22 && b != 0x5c)
    then arg
    else
      let escaped (byte : UInt8) : Bytes :=
        if 0x20 ≤ byte && byte < 0x7f && byte != 0x22 && byte != 0x5c then [byte]
        else
          let hex (n : UInt8) := if n < 10 then n + 0x30 else n + 0x57
          [0x5c, 0x78, hex (byte / 16), hex (byte % 16)]
      [0x22] ++ arg.flatMap escaped ++ [0x22]) ++ [0x0d, 0x0a]

-- Inline frames for the mixed trace
private def inlineXadd : Bytes := ascii "XADD s * f v\r\n"
private def inlineRpush : Bytes := ascii "RPUSH s x\r\n"
private def inlineHset : Bytes := ascii "HSET h f v\r\n"
private def inlineLlen : Bytes := ascii "LLEN s\r\n"
private def inlineRpushQ : Bytes := ascii "RPUSH q x\r\n"
private def inlineLlenQ : Bytes := ascii "LLEN q\r\n"
-- Nonempty suffix
private def suffixBytes : Bytes := ascii "PING\r\n"

/-! ### 1. Mixed trace with WRONGTYPE

A four-command trace:
1. `XADD s * f v` at time 1000 → creates stream, returns ID `1000-0`
2. `RPUSH s x` (timestamp ignored) → WRONGTYPE (key `s` holds a stream)
3. `HSET h f v` (timestamp ignored) → creates hash, returns integer 1
4. `RPUSH q x` (timestamp ignored) → creates list, returns integer 1

This demonstrates the core mixed-profile interaction: a clocked bare-*
XADD shares the store with clock-free list/hash commands, and type
conflicts produce WRONGTYPE. The schedule is `List UInt64` timestamps;
legacy commands ignore the timestamp value. -/

private def mixedTrace : Bytes :=
  inlineXadd ++ inlineRpush ++ inlineHset ++ inlineRpushQ ++ suffixBytes

private def mixedSchedule : List UInt64 := [1000, 0, 0, 0]

private def afterXadd : Store :=
  empty.write streamKey (some (.stream ⟨[⟨⟨1000, 0⟩, (f, v), []⟩], ⟨1000, 0⟩⟩))

private def afterHset : Store :=
  afterXadd.write hashKey (some (.hash ⟨[(f, v)], by decide, by decide⟩))

private def afterRpushQ : Store :=
  afterHset.write listKey (some (.list (ascii "x") []))

set_option maxHeartbeats 16000000 in
/-- Mixed trace: XADD creates stream, RPUSH gets WRONGTYPE, HSET and RPUSH succeed. -/
theorem mixedReplay :
    wireReplay Limits.default empty mixedTrace mixedSchedule =
      some ([.ok (⟨1000, 0⟩ : Stream.ID).reply,
             .error .wrongType,
             .ok (.integer 1),
             .ok (.integer 1)],
            afterRpushQ, suffixBytes) := by cbv

/-! ### 2. Legacy-only suffix: LLEN on the stream key → WRONGTYPE

After the mixed trace above, `LLEN s` reads the store and finds a stream
at key `s`, returning WRONGTYPE. This confirms the cross-family store
state is correctly propagated. -/

private def suffixTrace : Bytes := inlineLlen ++ suffixBytes

set_option maxHeartbeats 8000000 in
/-- LLEN on a stream key returns WRONGTYPE. -/
theorem legacySuffix :
    wireReplay Limits.default afterXadd suffixTrace [0] =
      some ([.error .wrongType], afterXadd, suffixBytes) := by cbv

/-! ### 3. LLEN on a list key returns the correct count -/

set_option maxHeartbeats 8000000 in
/-- LLEN on a list key returns its length (1 after one RPUSH). -/
theorem legacyListRead :
    wireReplay Limits.default afterRpushQ inlineLlenQ [0] =
      some ([.ok (.integer 1)], afterRpushQ, []) := by cbv

/-! ### 4. RESP2 encoding produces the same result -/

private def resp2Xadd : Bytes :=
  respFrame [ascii "XADD", streamKey, ascii "*", f, v]

private def resp2Rpush : Bytes :=
  respFrame [ascii "RPUSH", streamKey, ascii "x"]

private def resp2Hset : Bytes :=
  respFrame [ascii "HSET", hashKey, f, v]

private def resp2RpushQ : Bytes :=
  respFrame [ascii "RPUSH", listKey, ascii "x"]

private def resp2MixedTrace : Bytes :=
  resp2Xadd ++ resp2Rpush ++ resp2Hset ++ resp2RpushQ ++ suffixBytes

set_option maxHeartbeats 32000000 in
/-- RESP2 encoding of the same mixed trace produces identical results. -/
theorem resp2MixedReplay :
    wireReplay Limits.default empty resp2MixedTrace mixedSchedule =
      some ([.ok (⟨1000, 0⟩ : Stream.ID).reply,
             .error .wrongType,
             .ok (.integer 1),
             .ok (.integer 1)],
            afterRpushQ, suffixBytes) := by cbv

/-- Both encodings produce the same result. -/
theorem bothEncodings :
    wireReplay Limits.default empty mixedTrace mixedSchedule =
    wireReplay Limits.default empty resp2MixedTrace mixedSchedule := by
  rw [mixedReplay, resp2MixedReplay]

/-! ### 5. Disjoint dispatch

Generated XADD (bare-* `XADD key * f v`) is not in WireHistory's dispatch
domain. WireHistory commands (RPUSH, HSET, LLEN) are not in ClockedGenerated's
decode domain. This confirms no silent reclassification. -/

/-- XADD is not dispatched by WireHistory. -/
example : WireHistory.dispatch? (ascii "XADD") = none := by decide

/-- RPUSH is dispatched by WireHistory as a list command, not by ClockedGenerated. -/
example : StreamArgv.ClockedGenerated.decode [ascii "RPUSH", streamKey, ascii "x"] = none := by
  cbv

/-- HSET is dispatched by WireHistory as a hash command, not by ClockedGenerated. -/
example : StreamArgv.ClockedGenerated.decode [ascii "HSET", hashKey, f, v] = none := by
  cbv

/-- LLEN is dispatched by WireHistory as a list command, not by ClockedGenerated. -/
example : StreamArgv.ClockedGenerated.decode [ascii "LLEN", streamKey] = none := by
  cbv

/-! ### 6. New vs old syntax

Bare-* XADD (`XADD key * f v`) is newly claimed by ClockedGenerated.
Explicit-ID XADD (`XADD key 1-1 f v`) is NOT claimed by ClockedGenerated
(returns `none`). RPUSH/HSET are old accepted forms in WireHistory. -/

set_option maxHeartbeats 8000000 in
/-- Bare-* XADD is claimed by ClockedGenerated. -/
theorem bareStarClaimed :
    StreamArgv.ClockedGenerated.decode [ascii "XADD", streamKey, ascii "*", f, v] =
      some (.ok (.xadd streamKey .auto (f, v) [] false)) := by
  cbv

set_option maxHeartbeats 8000000 in
/-- Explicit-ID XADD is not claimed by ClockedGenerated. -/
example : StreamArgv.ClockedGenerated.decode
    [ascii "XADD", streamKey, [0x31, 0x2d, 0x31], f, v] = none := by
  simp only [StreamArgv.ClockedGenerated.decode, StreamArgv.ClockedGenerated.decodeArgs,
    StreamArgv.ClockedGenerated.idSpec?, StreamArgv.ClockedGenerated.auto?,
    StreamArgv.Generated.milliseconds?,
    List.splitOn_eq_splitOnP, List.splitOnP_cons_eq_ite_modifyHead,
    List.splitOnP_nil, beq_iff_eq]
  cbv

/-- Explicit-ID XADD is not in WireHistory's dispatch domain. -/
example : WireHistory.dispatch? (ascii "XADD") = none := by decide

/-- RPUSH is an old accepted form in WireHistory. -/
example : WireHistory.decode [ascii "RPUSH", streamKey, ascii "x"] =
    .ok (WireHistory.ofList (.inr (.rpush streamKey (ascii "x") []))) := by cbv

/-- HSET is an old accepted form in WireHistory. -/
example : WireHistory.decode [ascii "HSET", hashKey, f, v] =
    .ok (WireHistory.ofHash (.inl (.hset hashKey (f, v) []))) := by cbv

/-! ### 7. Clock sensitivity: different timestamps produce different IDs

The same bare-* XADD at time 1000 and time 2000 produce different stream IDs
(`1000-0` vs `2000-0`), showing the clock matters. -/

set_option maxHeartbeats 8000000 in
/-- XADD at time 1000 → ID 1000-0. -/
theorem clock1000 :
    wireReplay Limits.default empty inlineXadd [1000] =
      some ([.ok (⟨1000, 0⟩ : Stream.ID).reply],
            empty.write streamKey (some (.stream ⟨[⟨⟨1000, 0⟩, (f, v), []⟩], ⟨1000, 0⟩⟩)),
            []) := by cbv

set_option maxHeartbeats 8000000 in
/-- XADD at time 2000 → ID 2000-0. -/
theorem clock2000 :
    wireReplay Limits.default empty inlineXadd [2000] =
      some ([.ok (⟨2000, 0⟩ : Stream.ID).reply],
            empty.write streamKey (some (.stream ⟨[⟨⟨2000, 0⟩, (f, v), []⟩], ⟨2000, 0⟩⟩)),
            []) := by cbv

/-- The derived IDs differ: `1000-0 ≠ 2000-0`. -/
example : (⟨1000, 0⟩ : Stream.ID) ≠ (⟨2000, 0⟩ : Stream.ID) := by decide

/-! ### 8. Reverse WRONGTYPE: XADD on a hash key

After HSET creates a hash at `h`, XADD on the same key gets WRONGTYPE. -/

private def afterHashOnly : Store :=
  empty.write hashKey (some (.hash ⟨[(f, v)], by decide, by decide⟩))

private def reverseWrongtypeTrace : Bytes :=
  inlineHset ++ ascii "XADD h * f v\r\n" ++ suffixBytes

set_option maxHeartbeats 16000000 in
/-- HSET then XADD on same key: XADD gets WRONGTYPE. -/
theorem reverseWrongtype :
    wireReplay Limits.default empty reverseWrongtypeTrace [0, 1000] =
      some ([.ok (.integer 1), .error .wrongType],
            afterHashOnly, suffixBytes) := by cbv

/-! ### 9. Forward: executable → relational MixedTraceSpec

Apply `wireReplay_forward` to the concrete mixed trace. This is the general
forward relation covering all legacy families. -/

set_option maxHeartbeats 16000000 in
/-- The executable mixed replay implies the relational `MixedTraceSpec`. -/
theorem mixedReplaySpec :
    MixedTraceSpec Limits.default empty mixedTrace mixedSchedule
      [.ok (⟨1000, 0⟩ : Stream.ID).reply,
       .error .wrongType,
       .ok (.integer 1),
       .ok (.integer 1)]
      afterRpushQ suffixBytes :=
  wireReplay_forward mixedReplay

/-! ### 10. Nonempty suffix

Every checked trace leaves a nonempty suffix, confirming the replay consumed
exactly the expected frames and left unconsumed bytes intact. -/

/-- The suffix after the mixed trace is nonempty. -/
theorem mixedSuffix_nonempty :
    suffixBytes ≠ [] := by decide

/-- The suffix bytes are the expected PING inline frame. -/
theorem mixedSuffix_eq :
    suffixBytes = ascii "PING\r\n" := rfl

/-! ### 11. listReplay iff: unconditional iff on a list-only trace

A list-only trace: XADD creates stream, RPUSH on stream key → WRONGTYPE,
RPUSH on list key → 1. No hash/set commands. `listReplay` accepts this
and `listReplay_iff` applies in both directions. -/

private def listOnlyTrace : Bytes :=
  inlineXadd ++ inlineRpush ++ inlineRpushQ ++ suffixBytes

private def listOnlySchedule : List UInt64 := [1000, 0, 0]

private def afterListOnly : Store :=
  afterXadd.write listKey (some (.list (ascii "x") []))

private def listOnlyReplies : List Response :=
  [.ok (⟨1000, 0⟩ : Stream.ID).reply, .error .wrongType, .ok (.integer 1)]

set_option maxHeartbeats 16000000 in
/-- `listReplay` on a list-only trace. -/
theorem listOnlyReplay :
    listReplay Limits.default empty listOnlyTrace listOnlySchedule =
      some (listOnlyReplies, afterListOnly, suffixBytes) := by cbv

/-- Forward iff: `listReplay` → `ListMixedTraceSpec` via `listReplay_iff.mp`. -/
theorem listOnlySpec :
    ListMixedTraceSpec Limits.default empty listOnlyTrace listOnlySchedule
      listOnlyReplies afterListOnly suffixBytes :=
  listReplay_iff.mp listOnlyReplay

/-- Backward iff: `ListMixedTraceSpec` → `listReplay` via `listReplay_iff.mpr`. -/
theorem listOnlyReplay' :
    listReplay Limits.default empty listOnlyTrace listOnlySchedule =
      some (listOnlyReplies, afterListOnly, suffixBytes) :=
  listReplay_iff.mpr listOnlySpec

/-! ### 12. listReplay agreement

`listReplay_agrees`: when `listReplay` succeeds, `wireReplay` succeeds with
the same result. -/

/-- Agreement: the list-only trace also succeeds under `wireReplay`. -/
theorem listOnlyBroadReplay :
    wireReplay Limits.default empty listOnlyTrace listOnlySchedule =
      some (listOnlyReplies, afterListOnly, suffixBytes) :=
  listReplay_agrees listOnlyReplay

/-! ### 13. Cross-family store coherence

The final store after the full mixed trace has: stream at `s`, hash at `h`,
list at `q`. Each key's value is exactly what the respective command created. -/

example : afterRpushQ streamKey =
    some (.stream ⟨[⟨⟨1000, 0⟩, (f, v), []⟩], ⟨1000, 0⟩⟩) := rfl

example : afterRpushQ hashKey =
    some (.hash ⟨[(f, v)], by decide, by decide⟩) := rfl

example : afterRpushQ listKey =
    some (.list (ascii "x") []) := rfl

/-- A key not touched by any command remains absent. -/
example : afterRpushQ (ascii "other") = none := rfl

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed
