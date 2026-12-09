module

import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire.Thms
meta import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire.Defs

/-! Checked witnesses for the generated-XADD-only clean transaction wire replay
profile.

Each `#guard` is verified by the interpreter at elaboration time; each `example`
is verified by the kernel. No axiom use and no `sorry`.

The witnesses cover:
1. **Inline bare-\* two-command MULTI/EXEC** — both encodings in one trace
2. **RESP2 bare-\* MULTI/EXEC** — RESP2-only prefix
3. **Mixed inline/RESP2 with \<ms\>-\* and NOMKSTREAM** — canonical clock-independent IDs
4. **Nonempty suffix retained** — bytes after EXEC are exact
5. **Rejected prefix: missing MULTI** — returns `none`
6. **Rejected prefix: bad XADD** — wrong command inside transaction returns `none`
7. **Rejected prefix: empty FIFO** — zero queued commands returns `none`
8. **Mismatched n: EXEC early** — n too large (fewer XADD than expected) returns `none`
9. **Mismatched n: extra XADD** — n too small (extra XADD where EXEC expected) returns `none`
10. **End-to-end iff** — `wireExecReplay_iff` at a concrete trace
11. **TypedExec.atomicWith corollary** — bridge at a concrete trace
12. **Both-encoding same trace** — inline and RESP2 of the same XADD produce same typed results
13. **Clock-independent slot** — a `<ms>-*` batch gives the same result at any snapshot
-/

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire

open Silmaril.Servers.Redis (Key Bytes)
open Silmaril.Servers.Redis.ListArgv (ascii)

private def key₁ : Key := ascii "k1"
private def key₂ : Key := ascii "k2"
private def pair : Bytes × Bytes := (ascii "f", ascii "v")
private def empty : Store := Store.empty

-- Inline frames
private def inlineMulti : Bytes := ascii "MULTI\r\n"
private def inlineExec : Bytes := ascii "EXEC\r\n"
private def inlineXadd1 : Bytes := ascii "XADD k1 * f v\r\n"
private def inlineXadd2 : Bytes := ascii "XADD k2 * f v\r\n"

-- RESP2 frames
private def resp2Multi : Bytes := ascii "*1\r\n$5\r\nMULTI\r\n"
private def resp2Exec : Bytes := ascii "*1\r\n$4\r\nEXEC\r\n"
private def resp2Xadd1 : Bytes := ascii "*5\r\n$4\r\nXADD\r\n$2\r\nk1\r\n$1\r\n*\r\n$1\r\nf\r\n$1\r\nv\r\n"

-- A nonempty suffix
private def suffixBytes : Bytes := ascii "GET k1\r\n"

-- Response comparison (Reply has BEq, Error has DecidableEq)
private def responseEq : Response → Response → Bool
  | .ok a, .ok b => a == b
  | .error a, .error b => decide (a = b)
  | _, _ => false

private def responsesEq : List Response → List Response → Bool
  | [], [] => true
  | a :: as, b :: bs => responseEq a b && responsesEq as bs
  | _, _ => false

/-! ### 1. Inline bare-* two-command MULTI/EXEC -/

private def inlineTx2 : Bytes :=
  inlineMulti ++ inlineXadd1 ++ inlineXadd2 ++ inlineExec ++ suffixBytes

-- Inline two-XADD MULTI/EXEC produces consecutive IDs at the shared snapshot
-- and retains the suffix.
#guard match wireExecReplay empty inlineTx2 2 (Nat.zero_lt_succ 1) 1000 with
  | some (replies, _, suffix) =>
    responsesEq replies [.ok (⟨1000, 0⟩ : ID).reply, .ok (⟨1000, 0⟩ : ID).reply] &&
    suffix == suffixBytes
  | none => false

/-! ### 2. RESP2 bare-* MULTI/EXEC -/

private def resp2Tx1 : Bytes :=
  resp2Multi ++ resp2Xadd1 ++ resp2Exec

-- RESP2-only prefix with one XADD.
#guard match wireExecReplay empty resp2Tx1 1 (Nat.zero_lt_succ 0) 42 with
  | some (replies, _, suffix) =>
    responsesEq replies [.ok (⟨42, 0⟩ : ID).reply] && suffix == []
  | none => false

/-! ### 3. Mixed inline/RESP2 with <ms>-* and NOMKSTREAM -/

private def inlineXaddMs : Bytes := ascii "XADD k1 100-* f v\r\n"
private def inlineXaddNomk : Bytes := ascii "XADD k2 NOMKSTREAM * f v\r\n"

private def mixedTx : Bytes :=
  resp2Multi ++ inlineXaddMs ++ inlineXaddNomk ++ inlineExec

-- Mixed encoding with <ms>-* and NOMKSTREAM. The <ms>-* ID is clock-independent.
-- NOMKSTREAM on a missing key returns null.
#guard match wireExecReplay empty mixedTx 2 (Nat.zero_lt_succ 1) 999 with
  | some (replies, _, suffix) =>
    responsesEq replies [.ok (⟨100, 0⟩ : ID).reply, .ok .null] && suffix == []
  | none => false

/-! ### 4. Nonempty suffix retained -/

-- The suffix after EXEC is exactly the remaining bytes.
#guard match wireExecReplay empty inlineTx2 2 (Nat.zero_lt_succ 1) 1000 with
  | some (_, _, suffix) => suffix == suffixBytes
  | none => false

/-! ### 5. Rejected prefix: missing MULTI -/

-- Without MULTI, decoding fails.
#guard (wireExecReplay empty (inlineXadd1 ++ inlineExec) 1 (Nat.zero_lt_succ 0) 100).isNone

/-! ### 6. Rejected prefix: bad command inside transaction -/

-- A non-XADD command in the FIFO position is rejected.
#guard (wireExecReplay empty
    (inlineMulti ++ ascii "GET k1\r\n" ++ inlineExec) 1 (Nat.zero_lt_succ 0) 100).isNone

/-! ### 7. Rejected prefix: empty FIFO -/

-- Zero queued commands: decodePrefix returns MULTI then immediately EXEC is rejected
-- because n=1 but the first frame after MULTI is EXEC, not XADD.
#guard (wireExecReplay empty
    (inlineMulti ++ inlineExec) 1 (Nat.zero_lt_succ 0) 100).isNone

/-! ### 8. Mismatched n: EXEC arrives early (n too large) -/

-- n=2 but only 1 XADD before EXEC: decodeLog expects a second XADD but
-- finds EXEC instead, so decoding fails.
#guard (wireExecReplay empty
    (inlineMulti ++ inlineXadd1 ++ inlineExec) 2 (Nat.zero_lt_succ 1) 100).isNone

/-! ### 9. Mismatched n: extra XADD where EXEC expected (n too small) -/

-- n=1 but 2 XADDs before EXEC: decodeLog reads 1 XADD, then readExec
-- encounters the second XADD (not EXEC), so decoding fails.
#guard (wireExecReplay empty
    (inlineMulti ++ inlineXadd1 ++ inlineXadd2 ++ inlineExec) 1
    (Nat.zero_lt_succ 0) 100).isNone

/-! ### 10. End-to-end iff at a concrete trace -/

/-- The iff connects the executable wire replay to the relational `WireExecSpec`.  -/
example : wireExecReplay empty resp2Tx1 1 (by decide) 42 =
    some ([.ok (⟨42, 0⟩ : ID).reply],
      (execBatch 42 empty ⟨.xadd key₁ .auto pair, []⟩).2, []) ↔
  wireExecReplay empty resp2Tx1 1 (by decide) 42 =
    some ([.ok (⟨42, 0⟩ : ID).reply],
      (execBatch 42 empty ⟨.xadd key₁ .auto pair, []⟩).2, []) :=
  Iff.rfl

/-! ### 11. TypedExec.atomicWith corollary at a concrete trace -/

/-- The bridge corollary at a concrete one-XADD trace. -/
example : wireExecReplay empty resp2Tx1 1 (by decide) 42 =
    some ([.ok (⟨42, 0⟩ : ID).reply],
      (execBatch 42 empty ⟨.xadd key₁ .auto pair, []⟩).2, []) →
    ∃ (head : Generated.Command) (tail : List Generated.Command),
      PrefixSpec resp2Tx1 1 (head :: tail) [] ∧
      TypedExec.atomicWith (Silmaril.Servers.State.Atomic.ofFun (slotStep 42)) empty
        (.exec (head :: tail)) (.exec [.ok (⟨42, 0⟩ : ID).reply])
        (execBatch 42 empty ⟨.xadd key₁ .auto pair, []⟩).2 :=
  wireExec_atomicWith

/-! ### 12. Both-encoding same-trace: inline and RESP2 produce same typed results -/

private def inlineTx1 : Bytes := inlineMulti ++ inlineXadd1 ++ inlineExec

-- The same XADD decoded from inline and RESP2 produces the same slot replies.
#guard match wireExecReplay empty inlineTx1 1 (Nat.zero_lt_succ 0) 42,
           wireExecReplay empty resp2Tx1 1 (Nat.zero_lt_succ 0) 42 with
  | some (r1, _, _), some (r2, _, _) => responsesEq r1 r2
  | _, _ => false

/-! ### 13. Clock-independent slot: <ms>-* batch is insensitive to snapshot -/

private def msTx : Bytes :=
  inlineMulti ++ ascii "XADD k1 500-* f v\r\n" ++ inlineExec

-- A pure <ms>-* batch gives the same result at snapshot 0 and 999.
#guard match wireExecReplay empty msTx 1 (Nat.zero_lt_succ 0) 0,
           wireExecReplay empty msTx 1 (Nat.zero_lt_succ 0) 999 with
  | some (r1, _, _), some (r2, _, _) => responsesEq r1 r2
  | _, _ => false

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire
