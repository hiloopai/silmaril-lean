#!/usr/bin/env python3
"""Kernel-reduction wall-clock comparison: list vs KBytes/KTokens JSON lexer+parser.

Run from the repository root after `lake build +Silmaril.Formats.JsonDemo.KParser.Defs`:

    lake build --wfail +Silmaril.Formats.JsonDemo.KParser.Defs
    python3 -I benchmarks/json-kernel-bench/bench.py [n ...]

Each case is one `rfl` proof in an isolated Lean file.  The wall-clock time
(measured with `time`) includes ~0.3 s of Lean start-up and import, constant
across all cases.  `maxHeartbeats` is disabled so every case times out only
under the script's 300 s limit.

Six probe kinds per input size:
  list-lex          lex bytes = .ok expected_lex
                    (list cursor: O(1) List.tail per byte)
  k-lex-leaf        (klexBytes bytes).map (·.toLexed) = .ok expected_lex
                    SINGLE UNBOUNDED LEAF: each get? does (v >>> 8*i) % 256
                    on an n×8-bit bignum — O(n/W) per byte, O(n²/W) total
  k-lex-canon-8     (klex (KBytes.canon 8 (KBytes.leaf n (KBytes.leVal bytes)))).map (·.toLexed)
                    = .ok expected_lex
                    BALANCED BOUNDED LEAVES (≤8 bytes each): each get? descends
                    O(log n) levels and shifts on a ≤64-bit leaf — fast GMP path
  list-parse        parse bytes = .ok expected_value
  k-parse-leaf      kparseBytes bytes = .ok expected_value  (single unbounded leaf)
  list-parse-stage  parseTokens expected_lex = .ok expected_value
                    (parse-only, no lex overhead; list path)

Input workload: JSON array [0, 1, ..., n-1] (compact, no spaces).

Note: this benchmark measures specific cases; it does not prove asymptotic or
speedup claims.  The k-lex-leaf and k-parse-leaf probes use `klexBytes` /
`kparseBytes`, which pack the input into a single unbounded KBytes leaf; each
byte access requires bignum arithmetic (v >>> 8*i) % 256 on a full n×8-bit
bignum — O(n/W) per byte where W = 64.  The k-lex-canon-8 probe uses
KBytes.canon 8 to split the flat bignum into ≤8-byte (≤64-bit) leaves before
lexing; each get? stays in the fast GMP path and descends at most ⌈log₂(n/8)⌉
levels.  The list path accesses remaining bytes via List.tail, O(1) per step.
"""

import os
import subprocess
import sys
import tempfile
import time


# ---------------------------------------------------------------------------
# Workload generator
# ---------------------------------------------------------------------------

def array_bytes(n: int) -> list[int]:
    """Bytes of the compact JSON array [0, 1, ..., n-1]."""
    # e.g. [0,1,2] -> [0x5B, 0x30, 0x2C, 0x31, 0x2C, 0x32, 0x5D]
    s = "[" + ",".join(str(i) for i in range(n)) + "]"
    return list(s.encode("ascii"))


def compute_lex(n: int) -> tuple[list[tuple], int]:
    """Tokens and endOffset for the list lexer on array [0,...,n-1]."""
    tokens: list[tuple] = []
    offset = 0
    tokens.append(("arrayOpen", offset))
    offset += 1  # [
    for i in range(n):
        s = str(i)
        tokens.append(("number", offset, s))
        offset += len(s)
        if i < n - 1:
            tokens.append(("comma", offset))
            offset += 1  # ,
    tokens.append(("arrayClose", offset))
    offset += 1  # ]
    return tokens, offset


def lean_token(tok: tuple) -> str:
    if tok[0] == "arrayOpen":
        return f"⟨.arrayOpen, {tok[1]}⟩"
    if tok[0] == "arrayClose":
        return f"⟨.arrayClose, {tok[1]}⟩"
    if tok[0] == "comma":
        return f"⟨.comma, {tok[1]}⟩"
    if tok[0] == "number":
        return f'⟨.number "{tok[2]}", {tok[1]}⟩'
    raise ValueError(f"unknown token kind {tok[0]}")


def lean_lexed(tokens: list[tuple], end_offset: int) -> str:
    items = ", ".join(lean_token(t) for t in tokens)
    return f"⟨[{items}], {end_offset}⟩"


def lean_value(n: int) -> str:
    items = ", ".join(f'.number "{i}"' for i in range(n))
    return f"(.array [{items}])"


def lean_bytes(bs: list[int]) -> str:
    if len(bs) <= 20:
        return "[" + ", ".join(f"0x{b:02X}" for b in bs) + "]"
    # For longer lists, one per 16-byte row for readability
    rows = []
    for start in range(0, len(bs), 16):
        chunk = bs[start : start + 16]
        rows.append("  " + ", ".join(f"0x{b:02X}" for b in chunk))
    return "[\n" + ",\n".join(rows) + "]"


# ---------------------------------------------------------------------------
# Lean source generators
# ---------------------------------------------------------------------------

IMPORT = "import Silmaril.Formats.JsonDemo.KParser.Defs"
OPEN   = "open Silmaril.Formats.JsonDemo"
OPTS   = "set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in"


def source_list_lex(bs: list[int], tokens: list[tuple], end_offset: int) -> str:
    return f"""\
{IMPORT}
{OPEN}
{OPTS}
example : lex {lean_bytes(bs)} = .ok {lean_lexed(tokens, end_offset)} := rfl
"""


def source_k_lex(bs: list[int], tokens: list[tuple], end_offset: int) -> str:
    """Single unbounded leaf: klexBytes = klex (KBytes.leaf n (KBytes.leVal bytes))."""
    return f"""\
{IMPORT}
{OPEN}
{OPTS}
-- Single unbounded leaf: each get? shifts on an {len(bs)*8}-bit bignum.
example : (klexBytes {lean_bytes(bs)}).map (·.toLexed) =
    .ok {lean_lexed(tokens, end_offset)} := rfl
"""


def source_k_lex_canon(bs: list[int], tokens: list[tuple], end_offset: int,
                        chunk: int = 8) -> str:
    """Balanced bounded-leaf tree: KBytes.canon chunk splits the flat leaf.
    Each get? descends O(log n) levels and shifts on a ≤(chunk*8)-bit leaf.
    """
    n = len(bs)
    nleaves = max(1, (n + chunk - 1) // chunk)
    # The private def is defined first (no heartbeat option needed — it is
    # instantaneous).  The scoped options are applied only to the example,
    # which carries the actual kernel-reduction work.
    return f"""\
{IMPORT}
{OPEN}
-- Canon {chunk}-byte leaves: {n}-byte input → ≈{nleaves} leaves, each ≤{chunk*8} bits.
private def klexC{chunk} (bytes : List UInt8) :=
  klex (Silmaril.KBytes.canon {chunk}
    (Silmaril.KBytes.leaf bytes.length (Silmaril.KBytes.leVal bytes)))
{OPTS}
example : (klexC{chunk} {lean_bytes(bs)}).map (·.toLexed) =
    .ok {lean_lexed(tokens, end_offset)} := rfl
"""


def source_list_parse(bs: list[int], n: int) -> str:
    return f"""\
{IMPORT}
{OPEN}
{OPTS}
example : parse {lean_bytes(bs)} = .ok {lean_value(n)} := rfl
"""


def source_k_parse(bs: list[int], n: int) -> str:
    """Single unbounded leaf end-to-end: kparseBytes = kparse (KBytes.leaf n leVal)."""
    return f"""\
{IMPORT}
{OPEN}
{OPTS}
-- Single unbounded leaf: each byte access shifts on an {len(bs)*8}-bit bignum.
example : kparseBytes {lean_bytes(bs)} = .ok {lean_value(n)} := rfl
"""


def source_list_parse_stage(tokens: list[tuple], end_offset: int, n: int) -> str:
    """Parse-only, using the pre-specified Lexed as input (no lex overhead)."""
    return f"""\
{IMPORT}
{OPEN}
{OPTS}
example : parseTokens {lean_lexed(tokens, end_offset)} = .ok {lean_value(n)} := rfl
"""


# ---------------------------------------------------------------------------
# Runner
# ---------------------------------------------------------------------------

# (label, source_function, call_kind)
# call_kind:
#   "lex_bs"  fn(bs, tokens, end_offset)  -- lex probes
#   "bs_n"    fn(bs, n)                   -- full-parse probes
#   "lex_n"   fn(tokens, end_offset, n)   -- parse-stage probe
CASES = [
    ("list-lex",         source_list_lex,         "lex_bs"),
    ("k-lex-leaf",       source_k_lex,             "lex_bs"),  # single unbounded leaf
    ("k-lex-canon-8",    source_k_lex_canon,       "lex_bs"),  # balanced ≤8-byte leaves
    ("list-parse",       source_list_parse,        "bs_n"),
    ("k-parse-leaf",     source_k_parse,           "bs_n"),    # single unbounded leaf
    ("list-parse-stage", source_list_parse_stage,  "lex_n"),
]


def run_one(src: str, timeout: int = 300) -> tuple[float, str]:
    with tempfile.NamedTemporaryFile(suffix=".lean", mode="w", delete=False) as f:
        f.write(src)
        path = f.name
    try:
        t0 = time.perf_counter()
        result = subprocess.run(
            ["timeout", str(timeout), "lake", "env", "lean",
             "-DautoImplicit=false", "-DwarningAsError=true", path],
            capture_output=True, text=True,
        )
        elapsed = time.perf_counter() - t0
        if result.returncode == 0:
            status = "ok"
        elif result.returncode == 124:
            status = f"timeout ({timeout}s)"
        else:
            combined = (result.stdout + result.stderr).strip().replace("\n", " ")[:100]
            status = f"error: {combined}"
        return elapsed, status
    finally:
        os.unlink(path)


def main() -> None:
    ns = [int(a) for a in sys.argv[1:]] or [10, 30, 100]
    print("n\tcase\tseconds\tstatus", flush=True)
    for n in ns:
        bs = array_bytes(n)
        tokens, end_offset = compute_lex(n)
        for label, fn, call_kind in CASES:
            if call_kind == "lex_bs":
                src = fn(bs, tokens, end_offset)
            elif call_kind == "bs_n":
                src = fn(bs, n)
            else:  # lex_n
                src = fn(tokens, end_offset, n)
            elapsed, status = run_one(src)
            print(f"{n}\t{label}\t{elapsed:.2f}\t{status}", flush=True)


if __name__ == "__main__":
    main()
