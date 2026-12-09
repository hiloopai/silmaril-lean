"""Shared benchmark harness for Silmaril kernel timing benchmarks.

Importable by any benchmarks/* script.  Provides:
  - HARNESS: Lean source string defining `#kernel_time` and `#kernel_refl`
  - corpus_bytes(n): deterministic JSONL-style corpus, exactly n bytes
  - corpus(n_lines): n_lines of deterministic JSONL, bytes

Decoder pin
-----------
The n-ary scalar benchmark (`benchmarks/nary-scalar/`) measured results at:

  commit  351674395e63c8abf1931dd3f08598433f9e8662
  subject prelude/n-ary-storage: add NTree, NTokens, NBytes with routing proofs
  date    2026-12-01

That commit introduced `Silmaril.Prelude.NTokens.Thms` and
`Silmaril.Prelude.NBytes.Thms` (the decoders used by those benchmarks).
If the decoder changes, re-run and update the pinned commit in this file and
in the benchmark's README.

For the new packed-byte / KBytes session: pin the KBytes decoder commit in
your own benchmark's README and in the DECODER_COMMIT variable below before
sharing results.

Harness API
-----------
The two elaboration commands are pasted verbatim into generated Lean sources.
They require `import Lean.Elab.Command` at the top.

  #kernel_refl <name> : <prop>
    Adds `<name>` as a theorem proved by `Eq.refl`; does *not* time it.
    Use this to pre-warm the kernel cache for a following `#kernel_time`.

  #kernel_time <prop>
    Adds an anonymous theorem proved by `of_decide_eq_true (Eq.refl true)`
    and prints `KERNEL_MS <elapsed>` to the infoview / stdout.

Both elaborators require `Decidable <prop>` to be synthesisable.

Suggested module header for a generated case:
  import Lean.Elab.Command
  import Silmaril.Prelude.<YourDecoder>.Thms
  <HARNESS>
  set_option Elab.async false
  set_option maxRecDepth 100000
  set_option maxHeartbeats 0
  open …

Pattern for each timed run (baseline + 2 runs):
  #kernel_refl benchWf : bench.wf = true   -- warms the cache
  #kernel_time 1 = 1                        -- baseline
  #kernel_time <claim>                      -- first (reported as first_ms)
  #kernel_time <claim>                      -- second (reported as second_ms)

CSV output columns:
  rep, arity, query, bytes, run, status,
  baseline_ms, first_ms, second_ms, wall_s, max_rss_kib

status values: ok | timeout | deep-recursion | evaluates-to-false | error
"""

# Exact commit of the NTokens / NBytes decoder used by benchmarks/nary-scalar/.
# Update when the decoder changes; re-run results.
NTREE_DECODER_COMMIT = "351674395e63c8abf1931dd3f08598433f9e8662"

# Lean source for the two harness elaborators.  Paste verbatim after imports.
HARNESS = r"""
open Lean Elab Term Meta in
elab "#kernel_time " claim:term : command => Command.liftTermElabM do
  let proposition ← elabType claim
  Term.synthesizeSyntheticMVarsNoPostponing
  let proposition ← instantiateMVars proposition
  let inst ← instantiateMVars (← synthInstance (mkApp (Lean.mkConst ``Decidable) proposition))
  let proof := mkApp3 (Lean.mkConst ``of_decide_eq_true) proposition inst
    (mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
  let name ← mkFreshUserName `bench
  let start ← IO.monoNanosNow
  addDecl (.thmDecl { name, levelParams := [], type := proposition, value := proof })
  let elapsed := (← IO.monoNanosNow) - start
  logInfo m!"KERNEL_MS {elapsed.toFloat / 1e6}"

open Lean Elab Term Meta in
elab "#kernel_refl " name:ident " : " claim:term : command => Command.liftTermElabM do
  let type ← elabType claim
  Term.synthesizeSyntheticMVarsNoPostponing
  let type ← instantiateMVars type
  let some (α, lhs, _) := type.eq? | throwError "expected an equation"
  let value := mkApp2 (Lean.mkConst ``Eq.refl [← getLevel α]) α lhs
  addDecl (.thmDecl { name := name.getId, levelParams := [], type, value })
"""

# ---- Corpus generator ----

VOCAB = [b"alpha", b"beta", b"gamma", b"delta", b"epsilon", b"zeta", b"eta", b"theta",
         b"iota", b"kappa", b"lambda", b"mu"]


def corpus(n_lines: int) -> bytes:
    """JSONL-like logical lines, LF-terminated, deterministic from seed 12345."""
    out, state = [], 12345
    for i in range(n_lines):
        state = (state * 1103515245 + 12345) % (1 << 31)
        words = b" ".join(VOCAB[(state >> (4 * j)) % len(VOCAB)] for j in range(1 + state % 5))
        out.append(b'{"id": %d, "user": "u%d", "msg": "%s", "ok": %s}\n'
                   % (i, state % 97, words, b"true" if state & 1 else b"false"))
    return b"".join(out)


def corpus_bytes(n_bytes: int) -> bytes:
    """Return exactly `n_bytes` bytes from the deterministic corpus generator."""
    lines = max(1, n_bytes // 50 + 2)
    return corpus(lines)[:n_bytes]
