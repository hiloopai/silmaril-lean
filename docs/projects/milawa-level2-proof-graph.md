# Preserving proof sharing in Milawa Level 2 replay

Milawa's standalone proof files use numeric reader labels to share data.
The tree path at [#6183][parent] expands those references when it decodes
the typed appeal. Expanding Level 2 recipes and then checking the resulting
baseline tree multiplies that work. The opt-in replay now keeps explicit
proof references through the Level 2 phase. The original tree path is
available as a reference for differential checks.

## Check boundary

The reader assigns indices as it constructs objects. A reference resolves
to the object already read at its definition in that file. Each file starts
with an empty scope. The appeal decoder retains each source appeal once and
lists its premises by ordered indices. Each invocation uses a fresh context index and an empty array of proven conclusions. [Reader](../../opt-in/milawa/Silmaril/ProofFormats/Milawa/Defs.lean) ·
[Appeal decoder](../../opt-in/milawa/Silmaril/ProofFormats/Milawa/Level2/Dag/Defs.lean)

The graph checker reads each node's premises from the array of previously
proved conclusions. A missing or forward index fails. Baseline nodes use
the existing `checkStep`. A Level 2 node must satisfy its source guard.
The checker then instantiates the existing recipe, checks every recipe step
with the baseline checker using the ordered intermediate conclusions, and
compares the recipe's conclusion with the node's original formula. Indices
refer to exact data within the graph. Each graph check builds a symbol table
for arities. The proof shows that its key lookup equals the original list
lookup for every symbol, including duplicate keys. Formula comparison and
axiom and theorem membership use the original rules. [Graph and recipe checks](../../opt-in/milawa/Silmaril/Logic/Milawa/Level2/Dag/Defs.lean)

`Dag.derivable` proves that each returned root has a checked Level 1 appeal
in the supplied context. The proof constructs baseline appeals from the
already-derived premises and applies the same rule checker at each step.
The VERIFY path still compares the original raw statement to the proof's
raw conclusion and requires a checked root matching the decoded statement.
DEFINE compares the ordered roots to the generated termination obligations
and checks them in the prior theory with the proposed arity installed.
The first-switch authorization and its controls use the existing path.
Validity still assumes the prior theory, compatibility with the enabled
primitive and ordinal rules, and realization of admitted operations and
witnesses. [Graph theorem](../../opt-in/milawa/Silmaril/Logic/Milawa/Level2/Dag/Thms.lean) ·
[Admission theorems](../../opt-in/milawa/Silmaril/Logic/Milawa/FirstSwitch/Thms.lean)

## Event 4,676

The exact appeal is `FORCING-LOGIC.PROOFP-OF-BUILD.GENERIC-SUBSET-STEP`,
command SHA-256
`bfde02996108e85c7491401b16117ce4650c06311828734c2bae2fb11dd9a999`,
and proof SHA-256
`e1ab415a2ae7ea1f3e91830a3540131a1ef88acaa414b54b3b4e6d8b7162af94`.
It contains 12,723 distinct appeal nodes. Unfolding the source graph visits
2,123,049 nodes. A recurrence over the decoded source tree and the actual
recipes counts 9,249,681 baseline appeal visits in the expanded witness.

The following breakdown uses the first 300,000 visits to that baseline
witness, timed three times in the same candidate context. The membership
measurement applies to the theorem and axiom visits in that sample.

| Component | Time |
| --- | ---: |
| Formula syntax without an arity table lookup | 2.07s |
| Formula syntax with the exact arity table | 100.69s |
| Context membership for 35,283 axiom and theorem visits | 3.72s |
| Complete baseline steps | 106.24s |

All three isolated probes used the same explicitly untrusted projection of
prior headers. The original passed the guard and expanded its witness by
125s, then reached the wall bound during baseline checking.

| Native probe | Wall time | Peak RSS | Result at the wall bound |
| --- | ---: | ---: | --- |
| Original tree | 240.36s | 6.26 GiB sampled group RSS | Baseline checking in progress |
| Proof graph with list arities | 11.13s | 140,660 KiB | Exact root accepted |
| Proof graph with indexed arities | 1.41s | 142,916 KiB | Exact root accepted |

The warnings-strict build and the 233 reference differential cases passed.
The controls exercise malformed labels, forward references, a forged root,
changed context and arity, duplicate arity entries, a failing recipe step,
raw conclusion mismatch, and reversed DEFINE obligations.

## Ordered replay

All 1,045 records after the first switch through 5,657 passed with Level 2
active. The last event is `INSTALL-NEW-PROOFP-LEVEL3.PROOFP`, with command
SHA-256 `18b36f1e3f9c2c146abc9e539e5259f60ea6529700ece3b72444815604118c15`
and proof SHA-256
`cea8e5f648c499940be7ab8020e162b14f8beeddaf7e4e9ac99cb95007483dab`.
The exact stream through that event has SHA-256
`ad1e7fd7cab686422f94ded79a95e0812bdf02c3ffc76a2e3dbf3f98dbc41009`.
[Reconstruction provenance and manifest][reference]

The measured run reused #6183's checked seed-to-4,612 trace and checked
every subsequent event in 22 consecutive ranges. Each range began with
an untrusted projection of the preceding headers. At each join, the
previous checked output matched that projection structurally, including
the ordered arities, axioms, theorems, definition bodies, enabled primitive
and induction rules, and the active checker. The first-switch receipts
were formed and consumed together in the earlier checked switch range.
Post-switch admission uses their resulting active checker and the live
logical context. All 22 range boundaries matched. The run finished in
84.72s with up to eight workers, 5.44 GiB sampled aggregate RSS, and
2,411,448 KiB maximum individual worker RSS.

The public driver passed the 350-event smoke in 17.16s with 1,177,228 KiB
maximum RSS. The complete post-switch result comes from the linked ranges.
The endpoint is the fidelity VERIFY under Level 2.

Run from the repository with the pinned Lean toolchain and the local
[Level 3 reconstruction][reference].

```sh
lake --no-cache build --wfail SilmarilMilawa milawa-admission
python3 -I tools/milawa/check_level2.py --milawa-dir "$milawa"
python3 -I tools/milawa/replay.py --reconstructed "$milawa" --level3-through 5657
```

These commands start with the source seed and perform all first-switch
checks before entering the graph phase. The per-run state receipt records the resulting theory. Replaying the earlier seed-to-switch prefix in a single
process has the costs recorded in the parent guide. [Parent guide](milawa-lean-level3-prefix.md)

[parent]: https://github.com/hiloopai/silmaril-lean/pull/6183
[reference]: https://github.com/hiloopai/silmaril-lean/blob/15c400b3647399a62023bb346926e91c0b171811/docs/projects/milawa-level3-switch.md
