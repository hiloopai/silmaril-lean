# Asserted-leaf replay for the later Cerberus VC query

This first proof replay slice checks **only the 55 native `asserted` leaves** of the pinned writable-global `read_g` later VC proof. It is separate from the null-inversion rule slice and relies on the same-invocation [typed DAG/proof co-capture](cerberus-bmc-typed-or-dag.md#separate-opt-in-bind-the-typed-packet-to-the-proof-emitting-check), not on correlating independently produced files.

## Capture and check

Apply `typed-or-asserted-v1.patch` after `post-pop-vc-v1.patch`, `typed-or-dag-v1.patch`, and `typed-or-proof-bundle-v1.patch`. Follow the co-capture reproduction instructions with `SILMARIL_BMC_TYPED_OR_ASSERTED=1` in the enabled run. The original later check, immediate `get_proof`, and post-check ordered queue/tracker identity checks are unchanged. The new flag requires co-capture; unset retains the v1 bundle format and default behavior. Do not co-apply the separate null-inversion or lifetime overlays.

```sh
python3 tools/cerberus-bmc/split-typed-or-proof-bundle.py \
  "$out/1/typed.dag.bundle" "$out/1/packet.dag" "$out/1/later.z3-proof" "$out/1/asserted.sexp"
lake build --wfail +tests.cerberus.BmcAsserted +tests.cerberus.BmcTypedOr
lake env lean -DwarningAsError=true --run tools/cerberus-bmc/CheckAsserted.lean \
  "$out/1/packet.dag" "$out/1/asserted.sexp"
```

A v2 bundle appends the projection to the original typed packet and native proof. The observer walks the live proof using first-visit proof-node ordinals (root 0), and projects only actual premise-free `OP_PR_ASSERTED` nodes. Each row has an ordinal, empty proof premises, an **exact Boolean conclusion reference in the bundled typed DAG**, and either an ordered assertion slot or the actual tracker as its source. For repeated identical assertion roots the observer uses the first matching slot. No printed symbol or Z3 allocation ID crosses the boundary as identity. Unsupported proof nodes are not projected as premises or admitted by the Lean grammar. Hypotheses are not global assumptions.

Lean validates the typed DAG and every projected input join. It checks ordinals are strictly increasing and in bounds, and the tracker and installed implication at slot 1315 are present. `Asserted.validate_sound` proves that each accepted leaf's conclusion holds if the installed Boolean inputs and effective tracker hold under a shared interpretation of complete typed terms. Acceptance does not authenticate that arbitrary files came from a live run; attribution to the real proof DAG rests on the opt-in native observer and preserving the co-capture bundle. It does not check the root or any step above the leaves.

Two pinned runs reproduced the bundle byte for byte (SHA-256 `b2ff2a94d8c43fae867b1554426ce3560204f8471091b3776c37d25d6663d0f3`) and the 55-row projection (SHA-256 `2122101812cf822bd0fe0dade3badf2f6226817a5b18521c96c9551e5a8266de`). The 55 include 54 queue roots and one tracker. A foreign proof premise, replacement by another real Boolean conclusion, wrong installed slot and unsupported rule reject on the actual projection.

## Full replay blockers

- **Typed internal edges and new terms:** this slice only references terms already in the query DAG. Internal proof conclusions need a typed extension and exact premise/conclusion references, not extra globals or an opaque fallback. A useful next finite step is unit resolution with genuinely replayed parents; there are 235 unit-resolution nodes. Rewrites, congruence/monotonicity, transitivity, and definitional axioms need separately justified rules.
- **98 theory lemmas:** 44 datatype, 31 arithmetic `triangle-eq`, 8 arithmetic `farkas`, and 15 arithmetic without a subrule annotation. The separate null-recognizer lemma models one datatype shape, not the full datatype family. The arithmetic clauses need independent derivations or checked certificates; an unannotated `th-lemma` is not an axiom.
- **Local assumptions:** 48 `hypothesis` and 32 `lemma` nodes need a scope/discharge checker before a derived clause can be reused outside its hypothesis context. They cannot be submitted as asserted leaves.

The remaining 1,231 proof nodes are not replayed. **No verified UNSAT follows.**
