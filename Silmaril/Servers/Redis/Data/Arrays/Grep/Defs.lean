module

public import Silmaril.Servers.Redis.Data.Arrays.Scan.Defs

/-!
# ARGREP with one case-sensitive EXACT predicate over the Redis OSS 8.12.0 sparse-array model

This module adds `ARGREP key start end EXACT string [WITHVALUES] [LIMIT count]` to the ARSCAN
extension `Data.Arrays.Scan`. It reuses that extension's errors, its LIMIT check `checkLimit`,
its ordered occupied traversal `window`, its LIMIT cut `truncate` and its pair reply
`pairReply`, and through it the landed index conversion `parseIndex`, key lookup and
`Data.Store`. It adds no array representation, no traversal and no parser or routing. Every
`Scan.Command` (so every landed `Arrays.Command` and ARSCAN) runs through `Scan.step`
unchanged.

Source (`src/t_array.c` at 215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2):
* `argrepCommand` (lines 1199-1252) converts `start`, then `end`, with
  `arGrepParseBoundOrReply` (lines 987-1008), which for a numeric token is
  `getArrayIndexFromObject(arg, &index, 0)`: the conversion `parseIndex` models. It then parses
  the predicates and options in one pass, `arGrepParsePlanOrReply` (lines 1054-1141), where
  LIMIT is `getLongLongFromObjectOrReply` and a count at or below zero is refused: the checks
  `checkLimit` models. Only after that does it look up the key: WRONGTYPE for a non-array
  value, an empty array for a missing key. The handler never writes (`READONLY` in
  `src/commands/argrep.json`).
* It walks the same iterator as ARSCAN, `arScanIterInit`/`arScanIterNext`, over the resolved
  bounds. For each occupied slot it decodes the value with `arDecode` and tests the predicate;
  a slot that fails is skipped *before* LIMIT counts it (lines 1240-1248). EXACT is
  `arGrepBytesEqual` without NOCASE: equal length and `memcmp` (lines 934-946, 1149-1150).
* `arDecode` (`src/sparsearray.c` lines 1016-1048) gives back the bytes `ARSET` stored: the
  immediate integer and float encodings are taken only when they print back to the same bytes
  (lines 805-905), so encoding is invisible to EXACT, as it is to ARGET and ARSCAN.
* Without WITHVALUES the reply is the flat array of matching indices; with it, one nested
  `[index, value]` pair per match (lines 1242-1245), the same shape as ARSCAN. (The comment at
  lines 1197-1198 says `[idx value ...]`; the code and `argrep.json` nest the pairs.)

The model observes the logical reply, the error and the store. Slice layout and value encoding
are outside the observation. Bounds `-` and `+`, the MATCH, GLOB and RE predicates, several
predicates, AND/OR, NOCASE, repeated options, keyword spelling and byte decoding of numeric
arguments are not modeled.
-/

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Arrays

namespace Grep

open Scan (checkLimit window truncate pairReply)

/-- ARGREP's errors are ARSCAN's: the landed array errors and the two LIMIT errors. -/
abbrev Error := Scan.Error

abbrev Response := Except Error Reply

/-- ARGREP with one EXACT predicate, plus every ARSCAN and landed array form. Integers stand for
canonical decimal arguments. -/
inductive Command where
  | base (command : Scan.Command)
  /-- `ARGREP key start end EXACT pattern [WITHVALUES] [LIMIT count]`. -/
  | argrep (key : Key) (start stop : Int) (pattern : Bytes) (withValues : Bool)
      (limit : Option Int)
  deriving DecidableEq, Repr

/-- The pairs whose bytes equal `pattern`, byte for byte, in their order. -/
def selected (pattern : Bytes) (pairs : List (Nat × Bytes)) : List (Nat × Bytes) :=
  pairs.filter fun entry => decide (entry.2 = pattern)

/-- One match: its index, or with WITHVALUES the ARSCAN pair `[index, value]`. -/
def hitReply (withValues : Bool) (entry : Nat × Bytes) : Reply :=
  if withValues then pairReply entry else .integer entry.1

/-- The ARGREP reply: `start`, `end` and LIMIT are checked before the key lookup; the
predicate filters the traversal before LIMIT cuts it. -/
def grep (store : Store) (key : Key) (start stop : Int) (pattern : Bytes) (withValues : Bool)
    (limit : Option Int) : Except Error Reply := do
  let start ← (parseIndex start).mapError .base
  let stop ← (parseIndex stop).mapError .base
  let limit ← checkLimit limit
  let array ← (execute.lookup store key).mapError .base
  return .array ((truncate limit (selected pattern (window array start stop))).map
    (hitReply withValues))

def step (store : Store) : Command → Response × Store
  | .base command => Scan.step store command
  | .argrep key start stop pattern withValues limit =>
    (grep store key start stop pattern withValues limit, store)

def atomic : State.Atomic Store Command Response := State.Atomic.ofFun step

end Grep

end Silmaril.Servers.Redis.Data.Arrays

end
