# Milawa Level 8 standalone reference

ACL2 8.7 at `bc6f4f49e81a0711214a8d91f0d06e0e084d2204` generates
the Level 8 export from the Level 7 bootstrap image. The source suffix
starts with VERIFY `RANK-OF-CDR-OF-LOOKUP-WEAK` at 9,391 with Level 7
active. It contains 182 DEFINEs, 1,056 VERIFYs and one SWITCH.
Fidelity VERIFY at 10,628 precedes `SWITCH LEVEL8.PROOFP` at 10,629.
The export excludes the separate
`SPLIT-CONTROL` that occupied 9,391 in the standalone Level 7 fixture.
The independent Lean boundary is #6604 at
`52e47d13149bf7edcbff14b2827ea97a750e4173`.
The source reference base is #6508 at
`b76e1353988e618d4d1622fb9a38fac44a1292d6`.
This source reconstruction leaves historical download provenance unresolved.
[Source export][export] · [Level 7 reconstruction][level7] · [Lean boundary][lean] · [Historical provenance][first]

## Generate and audit

Prepare the pinned ACL2 checkout, runtime, Level 4 repair inputs and
the complete Level 7 generation products in the same checkout. The
driver checks the predecessor's regenerated proof manifest before and
after the build. It verifies the Level 8 source SHA-256s and the exact
prerequisites listed by the generated `Makefile-pdeps`. The invocations
from `$milawa/ACL2` run `make SHELL=/bin/bash ACL2=<checkout>/saved_acl2`
first with `-j1 acl2-images/level8-symmetry` and then with the 35
`.mpcert` targets printed by `plan`. Certifying the top book produces
the index, while separate targets save proofs referenced by that index.
The provisional build uses the source tactic harness's generation mode.
Its certificates and the digest audit identify the generated inputs.
The standalone replay checks the proof obligations in order.
Use local scratch outside the repo. Choose the job count to fit the
generation host. Each worker uses an 8 GiB SBCL dynamic space and a
512 MiB control stack.
[Pinned runtime and source archive][first] · [Source manifest][sources] · [Dependency manifest][deps] · [Upstream make rules][make]

```sh
tools="$PWD/tools/milawa-bootstrap"
milawa=/absolute/path/to/books/projects/milawa
context=/absolute/path/to/level4-context
scratch=$(mktemp -d)
ulimit -c 0
ulimit -f 2097152  # Bash in regular mode, 2 GiB per file
python3 -B "$tools/level8.py" plan "$milawa"
/usr/bin/time -v timeout --kill-after=8s 3600s \
  python3 -B "$tools/level8.py" generate "$milawa" "$scratch/build" \
  --context "$context" --jobs 6
python3 -B "$tools/level8.py" audit "$milawa" "$scratch/audit" --context "$context"
python3 -B "$tools/level8.py" inventory "$milawa" "$scratch/inventory" --context "$context"
```

`audit` and `inventory` each use a separate empty scratch directory.
The raw index includes its original FINISH. The cumulative streams
drop blank separator lines and the FINISH boundary of each stage, keeping
the remaining commands in order. The repaired stream substitutes the
two documented Level 4 paths at 5,722 and 5,723. The literal stream's
known missing path at 5,722 is a separate result. Manifest rows give
the proof SHA-256, byte count and source-relative path. The event-order
TSV pins the literal reference, global ordinal and command SHA-256
including trailing LF. The cumulative manifest covers the repaired
stream and the raw indexes. Proof files and images stay in local scratch.
[Level 4 path provenance][repairs] · [Stage manifest][manifest] · [Event order][events] · [Digest pins][pins]

All 35 source targets certified. The top book wrote the raw index
before [`crewrite-if-general-compiler.mpcert`][conditional] wrote
the conclusion and proof-validity files for 9,999 and 10,000. The
completed build populated both literal paths. The audit found zero
missing and zero repeated Level 8 proof paths. The stage manifest
contains 1,239 files comprising the 1,238 proofs and the raw index,
totaling 114,931,683 bytes. The cumulative manifest contains 10,630
files totaling 2,728,641,466 bytes.

The first make pass produced the new image, then failed on writes to
an absent `Proofs/level8` directory. After creating it, the remaining
five-job make completed in 2,506.78 s. The ongoing `evaluator-bldr-2`
job from the first pass completed alongside the retry. The retry
sampled peak process-group RSS of 6,035,263,488 bytes and peak
source-plus-scratch allocation of 7,786,348,032 bytes. The watchdog
used a 3,500 s cap, 48 GiB sampled group RSS limit, 20 GiB monitored
allocation limit and 400 GiB shared free-space floor. The reproduction
driver creates the directory before building and schedules all targets
in one make. The public inventory independently verified all hashes
and regenerated the census in a separate empty scratch directory in
10.52 s at 755,916 KiB peak RSS.

| Input | SHA-256 |
| --- | --- |
| Raw `Proofs/level8.events` | `d28fe3051a5fe2e72d89f47ebac7f424ef08d0842ce8a54de1d0b033d749e111` |
| Stage commands | `bb535eea29bc8184f7d2d322cfea261ab2e259097de5985bf005644e6b6a1d1b` |
| Cumulative literal commands | `4104bf83cef7d070d188626232122429479bfef45b18f2f811e4c4e69eeab6f7` |
| Cumulative repaired commands | `c56d0b3ccebaa4c9e375863bfca230b6fec3fdf44847cdb7ab7db42616fbe889` |
| Stage proof manifest | `7fb3c4202323bcada0313125fdad24399689195907f03ab2bc986a7feb03a30d` |
| Cumulative proof manifest | `997634c7b3ee81b34b0c69f92ab6fd5e5fb90033553c385660f3bd1dc8c37b07` |

| Record | Command SHA-256 | Proof SHA-256 |
| --- | --- | --- |
| Original VERIFY 9,391 | `a8de4559d4d2f742f78477714f57efef322260fcd62c4d93a9b483cf71352cc6` | `2109ee206983a2cd3238481826f2e7f9fc7f0da17d482286fe62f011938b1c16` |
| Fidelity VERIFY 10,628 | `31fb06cb1ccba3db00e48547be5a09d9267b220194346e224fb2c82fbc41f3ad` | `e3a3bfffe84c5ddb1ae0f4d814cb6069d4de6efbf524a478823342ba8a8a0904` |
| SWITCH 10,629 | `7180000d55f31b4b598ea3702208e3aeab47bb85b25d443cc82c07bf494709ba` | — |

The Level 8 step dispatcher recognizes `RW.CCSTEP-LIST-BLDR` and
`RW.COMPILE-TRACE`, passing `DEFS THMS ATBL` to each guard. Its fallback
is `LEVEL7.STEP-OKP X AXIOMS THMS ATBL`. The standalone SWITCH requires
the exact fidelity formula already in the theorem list. The active
Level 7 wrapper checks the 10,628 proof. The Level 8 native checker in
Lean remains open. [Level 8 dispatcher][checker8] · [Standalone kernel][kernel]

The emitted DEFINEs are `RW.COMPILE-TRACE-OKP` at 10,288,
`RW.CCSTEP-LIST-BLDR-OKP` at 10,575 and `LEVEL8.STEP-OKP` at 10,585.
The flag and delegates follow at 10,590, 10,592 and 10,594. The
four-argument `LEVEL8.PROOFP` wrapper is defined at 10,624. It checks
an outer `LEVEL8.PROOFP` appeal with zero children and two extras,
`(DEFS CORE)`. The definitions must be valid, arity-checked and drawn
from the axioms. `CORE` must be an appeal with the outer conclusion,
checked by the inner delegate with those definitions.
[Exact DEFINE pins][events]

## Continuous standalone replay

The continuous checker starts with the verified local Level 3 successor
core, SHA-256
`08b687cafcfbfca784e63a9c6ae720968923f6a65ad135efcc60fd5c56c4444f`.
The runner checks the core, the Level 3 predecessor manifest, ordered
Level 3 traces and the 5,659 handoff. Core provenance comes from the
earlier standalone run that created it. Replay verifies the full input
manifest then streams events 5,659 onward, through the original Level 8
switch and EOF in one process. This avoids the prior SBCL image-save
fault at the Level 5 handoff. A positive verdict requires exit 0, the
exact ordered command trace and `All commands have been accepted.`
Omit `--checked-level3` for a fresh standalone seed at event 1. Keep the
audited source tree and repair inputs fixed during replay. The staging
links point to the named source and repair directories verified by audit.
[Checked Level 3 core][level3] · [Prior image-save fault][handoff] · [Level 7 continuous terminal][positive7]

```sh
checked3=/absolute/path/to/trusted-local-checked-level3
/usr/bin/time -v timeout --kill-after=8s 14400s \
  python3 -B "$tools/level8.py" replay "$milawa" "$scratch/positive" \
  --context "$context" --checked-level3 "$checked3"
```

At publication the standalone positive is running, with terminal
verdict pending. It submits 4,971 ordered commands through 10,629.
Its 14,400 s watchdog uses the same disk and sampled RSS limits as
generation. The measured Level 7 run from this core took 6,398.72 s,
before adding the Level 8 suffix. The 14,400 s bound applies to this
attempt. The separate Lean #6604 controls cover SWITCH to Level 7.
[Level 7 standalone receipt][positive7] · [Lean controls][lean]

## Level 7 split appeals in the Level 8 export

The compact reader inspects each VERIFY root and each DEFINE termination
root, compares the VERIFY conclusion to its event, and checks the
fidelity formula against `LOGIC.FIDELITY-CLAIM` in the standalone
kernel. Per-file preorder uses the order of the original roots and
children. Object identity counts the stored shared nodes and repeated
references. It has no role in a proof verdict.

Level 7 dispatch adds only `CLAUSE.SPLIT-BLDR`. Its extras are
`(liftp liftlimit splitlimit clause)` in that order. A NIL `liftp`
disables lifting. With a true flag, zero uses unlimited lifting and a
positive natural selects bounded lifting. A zero split limit selects
`CLAUSE.SIMPLE-SPLIT`, while a positive limit selects
`CLAUSE.SIMPLE-LIMSPLIT`. The recognizer compares the original clause
formula and the ordered residual clause formulas against the actual
conclusion and children. Cleaning normalizes, removes and restores
clauses in the source order. The variant table groups the original
payloads by exact limit values, conditional shape and residual child
count class. Argument IFs follow function arguments and lambda actuals,
skipping quoted data and lambda bodies. Shape flags describe the input
terms, before lifting or normalization.
[Variants and first uses][variants] · [Methods][methods] · [Source split guard][guard] · [Source splitting and cleaning][split]

The complete scan found 75,746 split nodes in 766 original proof files,
covering 72 rows in the variant table. Two nodes match the #6604
restricted payload shape. Only bounded lifting occurs with lifting
enabled. The exact lift limits are 8 and 10, and the split limits are
0, 8, 10, 15 and 20. The first positive split limit occurs at 9,682,
node 3. The first negated top-level IF occurs at 9,400, node 3, and
the first double negation at 9,766, node 8,936. The original proof nodes
contain no `CLAUSE.SIMPLE-SPLIT-BLDR` or
`CLAUSE.LIMSPLIT-CUTOFF-BLDR-NICE` tag. Source recipe expansion is a
separate census and can emit the former.

For Lean, recover the exact guard and proof recipe using the source
predecessor generation image `level7-symmetry`. In the Level 8
generation image, `%switch-builder` has already redirected
`CLAUSE.SPLIT-BLDR` to the high appeal constructor. For each original
appeal, the predecessor builder can reconstruct the proof from the
exact ordered child conclusions and indexed premise placeholders.
Use the verified Level 6 and earlier graph lowering to check each
emitted node against the same context. Check the exact root formula
and keep payload order and shared premises. Conditional branching and
cleanup can expand a small native node into many inherited recipes.
[Builder and obligations][guard] · [High builder installation][install7] · [Earlier shared graph approach][lean]

The first source proof at 9,391 has 498 stored appeal nodes, 599 child
edges and six split nodes. The first uncovered case is preorder node 3.
Its extras use NIL lifting, lift limit 10 and split limit 0. Its single
structured literal has an outer IF and a nested argument IF, with zero
residual children. Node 36 requires an ordered single residual and node
141 uses bounded lifting with two residuals. Source builder probes bind
the exact conclusion and ordered premises for these nodes. They emitted
9, 4 and 19 stored nodes respectively, counting premise placeholders.
The builder uses `CLAUSE.SIMPLE-SPLIT-BLDR`, including conditional cases
that need a checked lowering in addition to the new Level 7 guard.

At 9,766 the original compact proof contains 227,006 stored appeal
nodes, 483,002 child edges and 9,497 split nodes. A single split at
preorder node 483 has nine input literals and 931 ordered residuals.
The source probe rebuilt that recipe with 4,250 stored nodes and
25,271 edges in 1.35 s after loading the proof. The single-case probe
peaked at 423,456 KiB RSS, including the warmed ACL2 image and decoded
original proof. At 9,998, bounded split node 3 takes a 31-literal clause
to seven residuals and emits a 312-node, 533-edge recipe. These are
per-node measurements. Lean's further lowering and baseline checks
remain separate measurements. Preserve shared premises and bound the
size of live recipe batches before attempting the large proofs.

The largest residual fan-out in the Level 8 export is 1,408 at 10,280,
node 2,101. The source recipe emits 8,511 nodes and 35,618 edges. The
widest original clause has 78 literals at 10,542, node 5,912. A bounded
source probe of both took 3.25 s at 410,520 KiB peak RSS. The 9,999
conclusion proof has the highest original edge count at 490,668, across
171,866 stored nodes. The full census gives file hashes and these counts
for each original proof. Fidelity at 10,628 has 42 stored nodes and one
split at node 2, with no lifting, split limit zero, one structured
conditional literal and one ordered residual.

In a precalculated case list use rows `(event preorder "proof-path" T)`
for single VERIFY roots and `NIL` in the last field for DEFINE proof
lists. The paths and ordinals come from the audited output. The probe
prints the source lift, split and cleaning sizes, graph sizes and
methods, then exits with status 44. The exact residual formulas are
compared in order and the generated recipe's conclusion is checked.
This diagnostic does not admit any proof or generate a checked state.
[Source recipe probe](../../tools/milawa-bootstrap/level8-split-probe.lsp)

```sh
(
  cd "$milawa/ACL2/bootstrap/level7"
  status=0
  SILMARIL_LEVEL8_PROBES="$cases" SBCL_USER_ARGS='--dynamic-space-size 4096 --control-stack-size 128' \
    timeout --kill-after=5s 120s ../../acl2-images/level7-symmetry \
    < "$tools/level8-split-probe.lsp" > "$scratch/probe.log" || status=$?
  test "$status" -eq 44
  grep -Fx LEVEL8-SPLIT-PROBE-COMPLETE "$scratch/probe.log"
)
```

## Remaining stages

The next generation image loads the Level 8 top book. Level 9 has 30
provisional targets, Level 10 has 18 and Level 11 has 28. Their
dependencies are serial at the image boundary. Level 11 is the last
declared switch. The user stage adds the `multiply.mpcert` export.
Level 8's added stage is about 2.60 times Level 7's size, and its
measured generation retry took about 42 minutes. Target counts give
no reliable upper bound for Levels 9–11. A source plan or a source
recipe test for the first original Level 7 split fits in minutes.
A Level 9 generation attempt can start from the audited Level 8
image and top book in a separate bounded window. Each continuous
standalone run from the Level 3 core budgets roughly 1 hour 47 minutes
for the already measured prefix through Level 7 before its new work.
Generation and replay of Levels 9–11 remain open.
[Terminal source inventory][terminal] · [Later image dependencies][make]

[first]: milawa-first-switch.md
[level7]: https://github.com/hiloopai/silmaril-lean/blob/b76e1353988e618d4d1622fb9a38fac44a1292d6/docs/projects/milawa-level7-switch.md
[lean]: https://github.com/hiloopai/silmaril-lean/blob/52e47d13149bf7edcbff14b2827ea97a750e4173/docs/projects/milawa-lean-level7-switch.md
[positive7]: https://github.com/hiloopai/silmaril-lean/pull/6508#issuecomment-7292452146
[repairs]: https://github.com/hiloopai/silmaril-lean/blob/f883fd8e16b011524e6e91ab3aee3a1c7a7d15f6/docs/projects/milawa-level4-switch.md
[level3]: https://github.com/hiloopai/silmaril-lean/pull/5891
[handoff]: https://github.com/hiloopai/silmaril-lean/pull/6402#issuecomment-7287313409
[make]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/Makefile
[export]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level8/level8.lisp
[conditional]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level8/crewrite-if-general-compiler.lisp#L173
[checker8]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level8.lisp
[kernel]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp
[install7]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level7/level7.lisp#L146
[guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/split-bldr.lisp
[split]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/split.lisp#L166
[sources]: ../../tools/milawa-bootstrap/level8-sources.tsv
[deps]: ../../tools/milawa-bootstrap/level8-dependencies.tsv
[events]: ../../tools/milawa-bootstrap/level8-event-order.tsv
[manifest]: ../../tools/milawa-bootstrap/level8-reference.tsv
[pins]: ../../tools/milawa-bootstrap/level8.json
[variants]: ../../tools/milawa-bootstrap/level8-variants.tsv
[methods]: ../../tools/milawa-bootstrap/level8-methods.tsv
[terminal]: ../../tools/milawa-bootstrap/bootstrap-terminal.tsv
