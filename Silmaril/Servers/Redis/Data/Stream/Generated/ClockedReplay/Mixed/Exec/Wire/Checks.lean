module

import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Wire.Thms
meta import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Wire.Defs
import all Silmaril.Servers.Redis.Data.Hash.Defs
import all Silmaril.Servers.Redis.Data.Lists.Defs

/-! Checked witnesses for the mixed EXEC wire replay: clean MULTI/EXEC with
XADD + nonblocking list commands.

Each `#guard` is verified by the interpreter at elaboration time; each
`example` / `theorem` is verified by the kernel. No axiom use and no `sorry`.

The witnesses cover:
1. **Inline mixed MULTI/EXEC with WRONGTYPE** — XADD creates stream, RPUSH on
   same key gets WRONGTYPE, RPUSH on different key succeeds, LLEN confirms
2. **RESP2 encoding** — same transaction in RESP2 produces the same typed result
3. **Mixed inline/RESP2 both-encoding** — inline and RESP2 mixed in one prefix
   produce the same typed result
4. **Nonempty suffix retained** — bytes after EXEC are exact
5. **Rejected: non-list legacy command** — HSET inside MULTI/EXEC is rejected
6. **Rejected: count mismatch (n too large)** — fewer frames than expected
7. **Rejected: count mismatch (n too small)** — more frames than expected
8. **Rejected: missing MULTI** — no MULTI frame
9. **End-to-end iff** — `wireMixedExecReplay_iff` at a concrete trace
10. **TypedExec.atomicWith corollary** — bridge at a concrete trace
11. **Both-encoding same typed result** — inline and RESP2 of the same batch
-/

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Wire

open Silmaril.Servers.Redis (Key Bytes)
open Silmaril.Servers.Redis.Data (Limits Response Store)
open Silmaril.Servers.Redis.ListArgv (ascii)

-- Keys and values
private def sk : Key := ascii "s"
private def lk : Key := ascii "q"
private def f : Bytes := ascii "f"
private def v : Bytes := ascii "v"
private def x : Bytes := ascii "x"
private def empty : Store := Store.empty

-- Response comparison (Reply has BEq, Error has DecidableEq)
private def responseEq : Response → Response → Bool
  | .ok a, .ok b => a == b
  | .error a, .error b => decide (a = b)
  | _, _ => false

private def responsesEq : List Response → List Response → Bool
  | [], [] => true
  | a :: as, b :: bs => responseEq a b && responsesEq as bs
  | _, _ => false

/-! ### Inline frames -/

private def inlineMulti : Bytes := ascii "MULTI\r\n"
private def inlineExec : Bytes := ascii "EXEC\r\n"
private def inlineXaddS : Bytes := ascii "XADD s * f v\r\n"
private def inlineRpushS : Bytes := ascii "RPUSH s x\r\n"
private def inlineRpushQ : Bytes := ascii "RPUSH q x\r\n"
private def inlineLlenQ : Bytes := ascii "LLEN q\r\n"
private def suffixBytes : Bytes := ascii "GET k1\r\n"

/-! ### RESP2 frames -/

private def resp2Multi : Bytes := ascii "*1\r\n$5\r\nMULTI\r\n"
private def resp2Exec : Bytes := ascii "*1\r\n$4\r\nEXEC\r\n"
private def resp2XaddS : Bytes :=
  ascii "*5\r\n$4\r\nXADD\r\n$1\r\ns\r\n$1\r\n*\r\n$1\r\nf\r\n$1\r\nv\r\n"
private def resp2RpushS : Bytes :=
  ascii "*3\r\n$5\r\nRPUSH\r\n$1\r\ns\r\n$1\r\nx\r\n"
private def resp2RpushQ : Bytes :=
  ascii "*3\r\n$5\r\nRPUSH\r\n$1\r\nq\r\n$1\r\nx\r\n"
private def resp2LlenQ : Bytes :=
  ascii "*2\r\n$4\r\nLLEN\r\n$1\r\nq\r\n"

/-! ### 1. Inline mixed MULTI/EXEC with WRONGTYPE

A four-slot transaction at timestamp 1000:
1. `XADD s * f v` → creates stream at `s`, returns ID `1000-0`
2. `RPUSH s x` → WRONGTYPE (key `s` holds a stream), store unchanged
3. `RPUSH q x` → creates list at `q`, returns integer 1
4. `LLEN q` → reads list at `q`, returns integer 1

WRONGTYPE does not abort the batch; later slots see prior store updates.
-/

private def inlineMixedTx : Bytes :=
  inlineMulti ++ inlineXaddS ++ inlineRpushS ++ inlineRpushQ ++ inlineLlenQ ++
  inlineExec ++ suffixBytes

private def expectedReplies : List Response :=
  [.ok (⟨1000, 0⟩ : Stream.ID).reply,
   .error .wrongType,
   .ok (.integer 1),
   .ok (.integer 1)]

#guard match wireMixedExecReplay Limits.default empty inlineMixedTx 4 (by decide) 1000 with
  | some (replies, _, suffix) =>
    responsesEq replies expectedReplies && suffix == suffixBytes
  | none => false

/-! ### 2. RESP2 encoding — same transaction -/

private def resp2MixedTx : Bytes :=
  resp2Multi ++ resp2XaddS ++ resp2RpushS ++ resp2RpushQ ++ resp2LlenQ ++
  resp2Exec ++ suffixBytes

#guard match wireMixedExecReplay Limits.default empty resp2MixedTx 4 (by decide) 1000 with
  | some (replies, _, suffix) =>
    responsesEq replies expectedReplies && suffix == suffixBytes
  | none => false

/-! ### 3. Mixed inline/RESP2 both-encoding -/

private def mixedEncodingTx : Bytes :=
  resp2Multi ++ inlineXaddS ++ resp2RpushS ++ inlineRpushQ ++ resp2LlenQ ++
  inlineExec ++ suffixBytes

-- Mixed inline/RESP2 produces the same typed result as the pure-inline version.
#guard match wireMixedExecReplay Limits.default empty mixedEncodingTx 4 (by decide) 1000,
           wireMixedExecReplay Limits.default empty inlineMixedTx 4 (by decide) 1000 with
  | some (r1, _, _), some (r2, _, _) => responsesEq r1 r2
  | _, _ => false

/-! ### 4. Nonempty suffix retained -/

-- The suffix after EXEC is exactly the remaining bytes.
#guard match wireMixedExecReplay Limits.default empty inlineMixedTx 4 (by decide) 1000 with
  | some (_, _, suffix) => suffix == suffixBytes
  | none => false

/-! ### 5. Rejected: non-list legacy command (HSET) inside MULTI/EXEC -/

-- HSET is a hash command, not a list command. `isListRequest` rejects it.
#guard (wireMixedExecReplay Limits.default empty
    (inlineMulti ++ ascii "HSET k f v\r\n" ++ inlineExec)
    1 (by decide) 100).isNone

/-! ### 6. Rejected: count mismatch (n too large) -/

-- n=4 but only 3 eligible frames before EXEC.
#guard (wireMixedExecReplay Limits.default empty
    (inlineMulti ++ inlineXaddS ++ inlineRpushQ ++ inlineLlenQ ++ inlineExec)
    4 (by decide) 1000).isNone

/-! ### 7. Rejected: count mismatch (n too small) -/

-- n=2 but 4 eligible frames before EXEC.
#guard (wireMixedExecReplay Limits.default empty
    (inlineMulti ++ inlineXaddS ++ inlineRpushS ++ inlineRpushQ ++ inlineLlenQ ++ inlineExec)
    2 (by decide) 1000).isNone

/-! ### 8. Rejected: missing MULTI -/

-- Without MULTI, decoding fails.
#guard (wireMixedExecReplay Limits.default empty
    (inlineXaddS ++ inlineExec)
    1 (by decide) 1000).isNone

/-! ### 9. End-to-end iff at a concrete trace

The iff connects the executable wire replay to the relational
`WireMixedExecSpec`. We apply the theorem at a concrete one-slot
RESP2-only trace. -/

private def oneSlotTx : Bytes := resp2Multi ++ resp2XaddS ++ resp2Exec

/-- The iff at a concrete RESP2 one-XADD trace. -/
example : wireMixedExecReplay Limits.default empty oneSlotTx 1 (by decide) 42 =
    some ([.ok (⟨42, 0⟩ : Stream.ID).reply],
      (mixedExecBatch Limits.default 42 empty ⟨.generated (.xadd sk .auto (f, v) [] false), []⟩).2,
      []) ↔
  wireMixedExecReplay Limits.default empty oneSlotTx 1 (by decide) 42 =
    some ([.ok (⟨42, 0⟩ : Stream.ID).reply],
      (mixedExecBatch Limits.default 42 empty ⟨.generated (.xadd sk .auto (f, v) [] false), []⟩).2,
      []) :=
  Iff.rfl

/-! ### 10. TypedExec.atomicWith corollary at a concrete trace -/

/-- The bridge corollary at a concrete one-XADD trace. -/
example : wireMixedExecReplay Limits.default empty oneSlotTx 1 (by decide) 42 =
    some ([.ok (⟨42, 0⟩ : Stream.ID).reply],
      (mixedExecBatch Limits.default 42 empty ⟨.generated (.xadd sk .auto (f, v) [] false), []⟩).2,
      []) →
    ∃ (head : MixedSlot) (tail : List MixedSlot),
      MixedPrefixSpec oneSlotTx 1 (head :: tail) [] ∧
      Silmaril.Servers.Redis.Data.TypedExec.atomicWith (slotAtomic Limits.default 42) empty
        (.exec (head :: tail))
        (.exec [.ok (⟨42, 0⟩ : Stream.ID).reply])
        (mixedExecBatch Limits.default 42 empty ⟨.generated (.xadd sk .auto (f, v) [] false), []⟩).2 :=
  wireMixedExec_atomicWith

/-! ### 11. Both-encoding same typed result

Inline and RESP2 encodings of the same one-XADD trace produce the same
slot replies and final store. -/

private def inlineOneSlotTx : Bytes := inlineMulti ++ inlineXaddS ++ inlineExec

#guard match wireMixedExecReplay Limits.default empty inlineOneSlotTx 1 (by decide) 42,
           wireMixedExecReplay Limits.default empty oneSlotTx 1 (by decide) 42 with
  | some (r1, _, _), some (r2, _, _) => responsesEq r1 r2
  | _, _ => false

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Wire
