module

import Silmaril.Formats.JsonDemo.KParser.Defs

open Silmaril.Formats.JsonDemo

-- Disable the heartbeat limit for the whole file; the small inputs (7–17 bytes)
-- finish quickly, but the KBytes reduction cost exceeds the CI default (200000).
set_option maxHeartbeats 0

/-! Kernel `rfl` fixture: list vs KBytes/KTokens JSON lexer and parser (small cases).

Each `example` proves definitional equality in Lean's kernel — the same standard
the kernel applies to `rfl` obligations in theorem proofs.  Three compact inputs
of 7–17 bytes exercise the lex, project-to-Lexed, and full-parse paths.

Run this file after building the library:

```
lake build --wfail +Silmaril.Formats.JsonDemo.KParser.Defs
time lake env lean -DautoImplicit=false -DwarningAsError=true \
    benchmarks/json-kernel-bench/JsonFixture.lean
```

For isolated per-path timing on larger workloads, see `bench.py`. -/

namespace JsonKernelBench

-- -------------------------------------------------------------------------
-- Input bytes  (compact JSON, no whitespace)
-- -------------------------------------------------------------------------

/-- `[1,2,3]` — 7 bytes, 7 tokens. -/
private def arr123 : List UInt8 :=
  [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x5D]

/-- `{"a":1}` — 7 bytes, 5 tokens. -/
private def obj1 : List UInt8 :=
  [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D]

/-- `[null,true,false]` — 17 bytes, 7 tokens. -/
private def ntf : List UInt8 :=
  [0x5B, 0x6E, 0x75, 0x6C, 0x6C, 0x2C,
   0x74, 0x72, 0x75, 0x65, 0x2C,
   0x66, 0x61, 0x6C, 0x73, 0x65, 0x5D]

-- -------------------------------------------------------------------------
-- Expected parsed values
-- -------------------------------------------------------------------------

private def arr123Val : Value := .array [.number "1", .number "2", .number "3"]
private def obj1Val   : Value := .object [("a", .number "1")]
private def ntfVal    : Value := .array [.null, .bool true, .bool false]

-- -------------------------------------------------------------------------
-- Expected token stream (Lexed) for the lex-only comparison
-- -------------------------------------------------------------------------

/-- `lex arr123` should produce seven tokens at consecutive byte offsets.
  `[` at 0  `1` at 1  `,` at 2  `2` at 3  `,` at 4  `3` at 5  `]` at 6
  endOffset 7. -/
private def arr123Lex : Lexed :=
  ⟨[⟨.arrayOpen, 0⟩, ⟨.number "1", 1⟩, ⟨.comma, 2⟩,
    ⟨.number "2", 3⟩, ⟨.comma, 4⟩, ⟨.number "3", 5⟩,
    ⟨.arrayClose, 6⟩], 7⟩

-- -------------------------------------------------------------------------
-- List path: kernel rfl checks
-- -------------------------------------------------------------------------

-- The list lexer produces the expected token stream for `[1,2,3]`.
example : lex arr123 = .ok arr123Lex := rfl

-- The list parser produces the expected values.
example : parse arr123 = .ok arr123Val := rfl
example : parse obj1   = .ok obj1Val   := rfl
example : parse ntf    = .ok ntfVal    := rfl

-- -------------------------------------------------------------------------
-- K path: kernel rfl checks
-- -------------------------------------------------------------------------

-- The K lexer, projected to `Lexed`, agrees with the list lexer on `[1,2,3]`.
-- `klexBytes` packs the list into a single KBytes leaf and runs `klex` over it;
-- `KLexed.toLexed` strips the stop offsets and converts the KTokens tree to a
-- flat list, recovering the same `Lexed` structure.
example : (klexBytes arr123).map (·.toLexed) = .ok arr123Lex := rfl

-- The K parser produces the same values as the list parser.
example : kparseBytes arr123 = .ok arr123Val := rfl
example : kparseBytes obj1   = .ok obj1Val   := rfl
example : kparseBytes ntf    = .ok ntfVal    := rfl

-- -------------------------------------------------------------------------
-- Cross-path agreement (forces BOTH reductions in one kernel check)
-- -------------------------------------------------------------------------
-- Note: cross-agreement on `ntf` (17 bytes) is excluded from this CI fixture
-- because the kernel reduces both parsers on a 136-bit bignum, taking several
-- minutes of kernel time — well above the CI budget.  It was verified once
-- in CI run 46560024876 (nightly-2026-11-05, all rfl ok) and is documented
-- in the benchmark README.  Only 7-byte inputs run here.

-- Both parsers agree on `[1,2,3]`.
example : parse arr123 = kparseBytes arr123 := rfl
-- Both parsers agree on `{"a":1}`.
example : parse obj1   = kparseBytes obj1   := rfl

-- -------------------------------------------------------------------------
-- K path, balanced bounded-leaf variant: `KBytes.canon 4`
-- -------------------------------------------------------------------------
-- `KBytes.canon 4 (KBytes.leaf n v)` rebuilds the leaf into a left-balanced
-- tree with ≤4-byte leaves.  Every `KBytes.get?` descends at most ⌈log₂(n/4)⌉
-- levels and then shifts on a ≤32-bit leaf value — the GMP fast path.
-- This is the production usage pattern; `klexBytes` (single unbounded leaf)
-- is a convenience wrapper for small prototyping inputs.
-- Note: canon-4 × klexBytes cross-agreement on `ntf` is also excluded for
-- the same kernel-budget reason; verified once in run 46560024876.

-- Canon-4 balanced tree: `arr123` (7 bytes) splits into 4+3 leaves.
-- Each `get?` descends one node level, then shifts on a ≤32-bit value.
example : (klex (Silmaril.KBytes.canon 4
    (Silmaril.KBytes.leaf arr123.length
      (Silmaril.KBytes.leVal arr123)))).map (·.toLexed) = .ok arr123Lex := rfl

-- End-to-end parse via `kparse` on a canon-4 balanced tree agrees
-- with the list parser on `[1,2,3]`.
example : kparse (Silmaril.KBytes.canon 4
    (Silmaril.KBytes.leaf arr123.length
      (Silmaril.KBytes.leVal arr123))) = .ok arr123Val := rfl

end JsonKernelBench
