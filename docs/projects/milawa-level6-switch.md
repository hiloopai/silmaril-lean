# Milawa Level 6 standalone reference

The pinned ACL2 8.7 source at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` exports 55 DEFINEs, 402
VERIFYs and one SWITCH at Level 6. The Level 5 checker is active for the ordered
suffix from 8,100 through fidelity VERIFY 8,556. Event 8,557 is
`SWITCH LEVEL6.PROOFP`. The isolated control uses index 8,558 when it
follows the switch. Proof files, command streams and images stay in
scratch. Historical bundle provenance remains unresolved.
[Level 5 predecessor #6258][base] · [Pinned Level 6 export][export]

## Generate and audit

Prepare the [Level 5 checkout][base] and the [Level 4 context][repairs].
This milestone needs the pinned `acl2-images/level5-symmetry` build product
and the verified Level 5 source export. The driver checks the existing
manifests through Level 5, makes `acl2-images/level6-symmetry`, and requests
only the 22 Level 6 provisional targets. Make runs from `ACL2` with
`SHELL=/bin/bash` and `ACL2=<checkout>/saved_acl2`. The pinned manifests
cover the new source files and every target's prerequisite list.
[Source file digests](../../tools/milawa-bootstrap/level6-sources.tsv) ·
[Make targets and prerequisites](../../tools/milawa-bootstrap/level6-dependencies.tsv) ·
[Image recipe][image]

```sh
tools="$PWD/tools/milawa-bootstrap"
scratch=$(mktemp -d)
milawa=/absolute/path/to/books/projects/milawa
context=/absolute/path/to/level4-context
ulimit -c 0
ulimit -f 2097152  # 2 GiB per file in Bash outside POSIX mode
/usr/bin/time -v timeout --kill-after=8s 60m \
  python3 -B "$tools/level6.py" generate "$milawa" "$scratch/build" \
  --context "$context" --jobs 7
python3 -B "$tools/level6.py" inventory "$milawa" "$scratch/inventory" --context "$context"
```

The top book can emit its index before the individual proof-producing
targets finish. Wait for all 22 targets before assigning a verdict to
missing paths. The audit records the exact literal path, event ordinal,
command digest and file digest for each event. It also writes separate
missing and repeated path lists. The literal cumulative stream still
encounters the absent Level 4 proof at 5,722. The replay stream uses
only the two earlier repairs at 5,722–5,723, with exact pinned contents
and explicit file names. All 457 Level 6 proof references are present at
distinct literal paths. [Earlier path provenance][repairs] ·
[Stage manifest](../../tools/milawa-bootstrap/level6-reference.tsv) ·
[All stream and order pins](../../tools/milawa-bootstrap/level6.json)

Seven-job generation from the existing Level 5 products took 617.15 s.
Sampled peak group RSS was 11,677,638,656 bytes, and the existing checkout
plus generation work peaked at 7,850,816,000 allocated bytes. The sandbox
had 18 CPUs, a 218,142,486,528-byte memory limit and about 468 GiB free.
The run had a 60-minute wall budget, a 48 GiB sampled group RSS limit,
a 20 GiB allocation limit and a 400 GiB free-space floor. The final
target was `factor.mpcert`. The first post-build audit found every file.
A cache-reuse run of the public generation command took 8.41 s in a
new workspace.

The stage manifest covers 458 files and 119,067,102 bytes. A normalized
streamed GNU tar with `gzip -n -1` was 30,529,509 bytes. The cumulative
manifest covers 8,558 files and 2,569,516,732 bytes.

| Artifact | SHA-256 |
| --- | --- |
| Raw `Proofs/level6.events` | `5d9f536cbe65d750ba099c890a453cae7f64dc27483527b3b6491aa4fbd7e9af` |
| Level 6 order TSV | `e2e19ea691f18ace6c40130310a30ecd7c7f9c35c8753d13c6937a3a87c57dbb` |
| Level 6 manifest | `763ef19758624186ea62ca91f8e1d986d4015310c09bb0cf76c6c66a26d0a5f7` |
| Cumulative manifest | `8df3337cb2109b1b879896f4a2c0c1731258ee057db2b8fc13eafebf692c0135` |
| Cumulative literal commands | `5bdb226cba8ddec90c3356eb24de5c27888ce2f306b1d2b8ac840dbdbdf0dc58` |
| Cumulative commands with Level 4 repairs | `755dddaaea76925be60e9f2e1d3f3b5d73fe524022e78a0d329ecd79ce6f462d` |
| Fidelity command | `47a6e63cb2840e94413013ee69ce8c6ef34a0b705aefb9a681e77edf417cb9d9` |
| Fidelity proof | `2c5e7529e33dfcce4a6dfb7e48bacd92cfc0f3e3874422734b9ba3df21bb2fcf` |
| SWITCH command | `c5b21288450b2f386ca397c9d5eaf28cfe25695c7df204a9228fbfc3c8f09229` |
| Isolated control command | `364f93b1e69e0f5a1cf2febfc089135b565f06de079b56413b39cf81a6b142af` |
| Isolated control proof | `bba9c1d613838cf61500774e91d01b6bbda42ff746003a6805b934c4697cd286` |

Command hashes include the trailing LF.

## Standalone replay and controls

The positive route starts with a fresh SBCL core built from the pinned
`milawa.lsp`. Every event through the switch and control is checked
in one process. Source exporter FINISH records are omitted.

```sh
/usr/bin/time -v timeout --kill-after=8s 180m \
  python3 -B "$tools/level6.py" replay "$milawa" "$scratch/positive" --context "$context"
```

The linked route creates a local Level 5 checkpoint by checking the
ordered history and passing FINISH after event 8,099. It can start at a
fresh seed or use the exact checked Level 3 successor core from the
[#5891 replay][level3]. The pinned Level 3 handoff is the one also used
in [#6258][base]. Omit `--checked-level3` to create the Level 5 core
from the base. The controls check every event from 8,100 through 8,555
and save a second local checkpoint. FINISH saves the live standalone
checker just before the next event, preserving its event number and
active checker. Each case loads the same core in a fresh process. The
positive and predecessor control both check fidelity before evaluating
the identical appeal. The omission case sends only SWITCH at that
boundary. Each verdict requires the exact command trace and exit status.
A core's provenance comes from the trusted local replay that actually
produced it. The receipt hashes tie together its bytes, input stream and
log for that run.

```sh
checked_level3=/absolute/path/to/trusted-local-checked-level3
/usr/bin/time -v timeout --kill-after=8s 120m \
  python3 -B "$tools/level6.py" checkpoint "$milawa" "$scratch/checked-level5" \
  --context "$context" --checked-level3 "$checked_level3"
/usr/bin/time -v timeout --kill-after=8s 90m \
  python3 -B "$tools/level6.py" controls "$milawa" "$scratch/controls" \
  --context "$context" --trusted-local-level5 "$scratch/checked-level5"
python3 -B "$tools/level6.py" replay "$milawa" "$scratch/literal" --literal \
  --context "$context" --checked-level3 "$checked_level3"
```

The control is a singleton clause containing `(QUOTE T)`. It has one
`CLAUSE.OBVIOUS-TERM-BLDR` child proving the same clause. The Level 6
native appeal uses `CLAUSE.SIMPLE-SPLIT-BLDR` with the original clause as
extras, and the source split produces the corresponding one-element
premise list. An independent ACL2 source diagnostic checks the Level 5
root rejection, the child and Level 6 root guards, an omitted-child
mutation and baseline `LOGIC.PROOFP` of the same conclusion. Run that
diagnostic in the interface image, which retains the baseline builders.
[Control source diagnostic](../../tools/milawa-bootstrap/level6-source-control.lsp) ·
[Simple split and guard][split]

```sh
(
  cd "$milawa/ACL2/bootstrap/level6"
  status=0
  ../../acl2-images/interface-acl2 < "$tools/level6-source-control.lsp" > "$scratch/control-source.log" || status=$?
  test "$status" -eq 44
  grep -q '^ :LEVEL6-CONTROL-GUARD-AND-BASELINE-CHECKED$' "$scratch/control-source.log"
)
```

| Case | Required live verdict |
| --- | --- |
| Literal | At 5,722, the original Level 4 proof path is missing |
| Positive | Accept 8,556 fidelity, 8,557 SWITCH and 8,558 control, then reach EOF |
| Fidelity omitted | SWITCH at 8,556 fails with `The fidelity claim has not been proven` |
| Predecessor control | The same appeal at 8,557 fails with `The proof was rejected` |

The public inventory, source control diagnostic and literal replay have
passed. In the measured literal run the checker restored the pinned
Level 3 core, checked the subsequent input in order and exited 1 at
`Proofs/level4/admit-definition-of-not.proofs`. The linked and fresh-seed
standalone switch runs are in progress.

## Transition contract

The three native predicates take `X ATBL` and run before fallback to
`LEVEL5.STEP-OKP X AXIOMS THMS ATBL`. The wrapper retains the six
axiom and 40 Level 5 theorem memberships and prepends
`THEOREM-NOT-OF-NOT-UNDER-IFF` as the 41st theorem gate. It requires
`MAPP` and arities `NOT/1`, `EQUAL/2`, `IFF/2`, and `IF/3`. Proof and
proof-list delegates use a shared recursion. The proof mode checks the
current step, then the list of children. The list mode checks each
proof in order.
[Source checker][checker] · [Exact dispatcher](../../tools/milawa-bootstrap/level6-dispatcher.tsv)

| DEFINE | Event |
| --- | ---: |
| `CLAUSE.SIMPLE-SPLIT-BLDR-OKP` | 8,315 |
| `CLAUSE.SIMPLE-LIMSPLIT-BLDR-OKP` | 8,348 |
| `CLAUSE.FACTOR-BLDR-OKP` | 8,504 |
| `LEVEL6.STEP-OKP` | 8,513 |
| `LEVEL6.FLAG-PROOFP-AUX` | 8,518 |
| `LEVEL6.PROOFP-AUX` | 8,520 |
| `LEVEL6.PROOF-LISTP-AUX` | 8,522 |
| `LEVEL6.PROOFP` | 8,552 |

The fidelity formula reads as follows.

```lisp
(POR* (PEQUAL* (LOGIC.APPEALP X) (QUOTE NIL))
      (POR* (PEQUAL* (LEVEL6.PROOFP X AXIOMS THMS ATBL) (QUOTE NIL))
            (PNOT* (PEQUAL* (LOGIC.PROVABLEP (LOGIC.CONCLUSION X)
                                            AXIOMS THMS ATBL)
                           (QUOTE NIL)))))
```

The inventory compares the exact decoded proof conclusion for each VERIFY
with the command. At 8,556 it also compares the statement with the
standalone kernel's fidelity constructor. SWITCH tests membership in
the already admitted theorem list before updating the active checker.
[Standalone kernel][kernel]

## Proof-method inventory

The compact reader traverses all original VERIFY roots and the ordered
DEFINE termination roots. The counts visit each shared appeal node once
per file in preorder. The audit pins a full method summary with first
event and first preorder node and a detailed index for the five missing
Level 5 methods and inherited Level 4 cutoff in the [Lean slice][lean].
The inventory reports uses and proof shape. The standalone replay
supplies proof acceptance.

| Method | Proof files | Distinct nodes per file, summed | First event | First preorder node |
| --- | ---: | ---: | ---: | ---: |
| `CLAUSE.DISJOINED-UPDATE-CLAUSE-BLDR` | 158 | 1,317 | 8,100 | 48 |
| `CLAUSE.UPDATE-CLAUSE-IFF-BLDR` | 369 | 72,316 | 8,100 | 2 |
| `RW.EQTRACE-BLDR` | 267 | 26,352 | 8,100 | 81 |
| `CLAUSE.UPDATE-CLAUSE-BLDR` | 203 | 26,949 | 8,106 | 1 |
| `RW.EQTRACE-CONTRADICTION-BLDR` | 3 | 556 | 8,338 | 6,798 |
| `CLAUSE.LIMSPLIT-CUTOFF-BLDR-NICE` | 0 | 0 | — | — |

Event 8,100 is `DEFINE CLAUSE.FLAG-SIMPLE-TERMP`. Its proof file
`Proofs/level6/admit-clause.flag-simple-termp.proofs` has SHA-256
`ceca880418e387b138470a5dd7971b37fdc7538eadfcfea539f579abc76f98f4`.
The complete summary covers 105 observed method spellings, plus the
zero-count cutoff row.
[Method counts and first uses](../../tools/milawa-bootstrap/level6-methods.tsv)

[base]: https://github.com/hiloopai/silmaril-lean/blob/9f5b7fa734930740b46aaa019005708bbdf8888b/docs/projects/milawa-level5-switch.md
[repairs]: https://github.com/hiloopai/silmaril-lean/blob/f883fd8e16b011524e6e91ab3aee3a1c7a7d15f6/docs/projects/milawa-level4-switch.md
[level3]: https://github.com/hiloopai/silmaril-lean/pull/5891
[lean]: https://github.com/hiloopai/silmaril-lean/pull/6390
[export]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level6/level6.lisp
[image]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level6/make-image.lsp
[checker]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level6.lisp
[split]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-split-bldr.lisp#L296
[kernel]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L1675
