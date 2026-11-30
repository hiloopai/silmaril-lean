# Milawa Level 7 standalone reference

ACL2 8.7 at `bc6f4f49e81a0711214a8d91f0d06e0e084d2204` generates the
Level 7 source segment at events 8,558–9,390. It has 83 DEFINEs, 749 VERIFYs
and one SWITCH. The Level 6 checker is active from `DEFINE CLAUSE.CASESPLIT`
at 8,558 through fidelity VERIFY 9,389. Event 9,390 is
`SWITCH LEVEL7.PROOFP`. The source order excludes the isolated Level 6
control appended to the [Level 6 positive][level6-positive]. This is a
source reconstruction with historical download provenance still unresolved.
The [native Lean boundary][lean] covers a restricted Level 6 checker.
[ACL2 export][export] · [Level 6 reference][level6] · [First-switch provenance][first]

## Generate and audit

Prepare an external pinned ACL2 tree with the [first-switch runtime][first],
the [Level 4 repair inputs][repairs], and the verified Level 6 source products,
including the Level 6 image and top book. Use the same checkout for generation.
The driver audits the predecessor proofs before making the Level 7 image
and the 19 Level 7 provisional targets. It checks the exact generated
`Makefile-pdeps` prerequisites for those targets before invoking make.
[Source SHA-256s](../../tools/milawa-bootstrap/level7-sources.tsv) ·
[Make targets and dependencies](../../tools/milawa-bootstrap/level7-dependencies.tsv) ·
[Upstream image rules][make]

```sh
tools="$PWD/tools/milawa-bootstrap"
milawa=/absolute/path/to/books/projects/milawa
context=/absolute/path/to/level4-context
scratch=$(mktemp -d)
ulimit -c 0
ulimit -f 2097152  # Bash in regular mode, 2 GiB per file
python3 -B "$tools/level7.py" plan "$milawa"
/usr/bin/time -v timeout --kill-after=8s 60m \
  python3 -B "$tools/level7.py" generate "$milawa" "$scratch/build" \
  --context "$context" --jobs 6
python3 -B "$tools/level7.py" inventory "$milawa" "$scratch/inventory" --context "$context"
```

The two make invocations in the driver run from `$milawa/ACL2` with
`SHELL=/bin/bash ACL2=<checkout>/saved_acl2`. The first runs
`-j1 acl2-images/level7-symmetry`. The second runs `-j6` with the 19
`.mpcert` paths printed by `plan`. A build reusing the predecessor products
completed in 598.75 s. Sampled peak process-group RSS was 13,395,709,952
bytes, and checkout plus output peaked at 7,296,973,824 allocated bytes.
The 18-CPU host started with 203 GiB of RAM and about 444 GiB of free disk.
The generation watchdog limited wall time to 3,600 s, sampled group RSS to
48 GiB, and monitored allocation to 20 GiB. It stopped work below a
400 GiB free-space floor on this shared filesystem. Reduce the job count to
fit the memory budget of the reproduction host. The public `generate`
command passed on the populated checkout with an empty scratch directory
in 9.69 s. The public `inventory` command passed in 7.20 s in a separate
empty directory.

The top book wrote `Proofs/level7.events` before `limlift.mpcert` finished.
At that point events 8,863–8,922 referenced 60 absent files. The first was
`Proofs/level7/thm-forcing-logic.term-atblp-of-car-of-clause.lift1.proof`.
After the source [`limlift` book][limlift] completed, all 60 entries were
present at their literal paths. The complete export has zero missing and
zero repeated Level 7 proof paths. The cumulative literal stream still
has the known missing path at 5,722. The replay stream uses the two
explicit Level 4 replacements at 5,722–5,723. It makes no Level 7
replacements. [Earlier path provenance][repairs]

The Stage 7 manifest covers 833 distinct files (832 proofs plus the raw
index) totaling 44,193,051 bytes. The cumulative manifest covers 9,391
files totaling 2,613,709,783 bytes. The manifest rows give SHA-256, byte
count and source-relative path. The order TSV gives the exact command
hash including the trailing LF, ordinal, literal reference and proof
hash. All payloads and images stay in local scratch. Keep the audited source tree and repair
inputs fixed throughout replay. The checker reads them through the
explicit stage links made by the audit.
[Stage manifest](../../tools/milawa-bootstrap/level7-reference.tsv) ·
[Event order](../../tools/milawa-bootstrap/level7-event-order.tsv) ·
[All stream and audit hashes](../../tools/milawa-bootstrap/level7.json)

| Artifact | SHA-256 |
| --- | --- |
| Raw `Proofs/level7.events` | `a94acb2a90ef655a15a93d2bb92a45d433d3fcf2270d62fb6cdd48891e85f7ee` |
| Stage manifest | `00c042bbfbf324f01fd5348bd2978ec434c76b3071a5ef4a3c3d5b8112a29e0c` |
| Cumulative manifest | `05374a3587782e762576c1203c124705387226a2cbf6d0d136c746a10e277e40` |
| Cumulative literal stream | `8ea9db870b8e941277292dc63ef43403a363c4972d1960dbbf45285ba8c4ac43` |
| Cumulative stream with Level 4 repairs | `766b5f7440028227454b75b93931f301ac5abbd5bf3123822112d6db6698c6c6` |
| Continuous positive stream with isolated control | `3c2bddb166014b544e1f76802840176f83ffe0ebb39f77a2abbfe49b379c3c23` |
| Fidelity command, 9,389 | `76a81d90207c6e13bd7add8ae10455def110f41273aabb46c88d3e28779822ca` |
| Fidelity proof | `d546a49240ea5fa1adc97ab505d1a52e2578bb59974f390b7ea44450f55f94b7` |
| SWITCH command, 9,390 | `1c5e24066ede1cf11a0ced86c9f3baa9544189debb696232bfac8ff91711a822` |

## Continuous standalone replay

The measured runs load the locally produced [checked Level 3 core][level3]
with SHA-256
`08b687cafcfbfca784e63a9c6ae720968923f6a65ad135efcc60fd5c56c4444f`.
The runner verifies the core, predecessor manifest, ordered Level 3
command traces and handoff event number. Trust in the core comes from the
actual earlier standalone run that produced it. The runner sends events
from 5,659 in one process and checks the complete expected ordered
command trace and terminal marker. Omit `--checked-level3` to start
from a fresh standalone base at event 1. The bounds below apply to the
linked runs. Use a larger wall-time allowance for a fresh run once
resourced; the previous Level 6 fresh positive alone took 9,145.53 s.
[Prior replay receipt][level6-positive]

```sh
checked3=/absolute/path/to/trusted-local-checked-level3
/usr/bin/time -v timeout --kill-after=8s 12600s \
  python3 -B "$tools/level7.py" replay "$milawa" "$scratch/positive" \
  --context "$context" --checked-level3 "$checked3"

for control in missing-fidelity predecessor-control; do
  /usr/bin/time -v timeout --kill-after=8s 9000s \
    python3 -B "$tools/level6-continuous.py" "$control" "$milawa" "$scratch/$control" \
    --context "$context" --checked-level3 "$checked3"
done
```

Each stream omits the stage exporters' FINISH commands. EOF ends the
positive process. The negatives end at the expected error and SBCL exit
status 1. This bypasses the previously observed SBCL image-save failure at
the Level 5 handoff. The original prefix is checked in every stream from
the same verified start. SBCL uses the pinned runtime with an 8 GiB dynamic
space and 512 MiB control stack per checker. The three independent
checkers fit concurrently on the measured host. Each has a 48 GiB
sampled RSS limit, 20 GiB allocation limit for the source and its scratch,
and the shared 400 GiB floor. The conservative local commands above run
them serially. [Image-save failure][handoff]

| Standalone stream | Required exact terminal result | At publication |
| --- | --- | --- |
| Level 7 positive | Fidelity at 9,389, SWITCH at 9,390, isolated appeal at 9,391, successful EOF | Running |
| Level 6 omission | Delete only fidelity from the switch stream. SWITCH fails at 8,556 with `The fidelity claim has not been proven` | Running |
| Level 6 predecessor | Keep fidelity and omit SWITCH before the identical `SIMPLE-SPLIT-CONTROL`. Rejection at 8,557 with `The proof was rejected` | Running |
| Level 6 positive | Accept the same `SIMPLE-SPLIT-CONTROL` at 8,558 then reach EOF | Passed from fresh seed in #6402 |

The appended Level 7 control is a local fixture after the original switch.
It uses the exact `CLAUSE.SPLIT-BLDR` appeal for the singleton clause
`((QUOTE T))`, with no child proofs and extras
`(NIL 0 0 ((QUOTE T)))`. The ACL2 source diagnostic checks exact builder
output, rejection by the Level 6 step guard, acceptance by the Level 7
step guard, rejection of a non-natural limit, and a same-conclusion
lowering checked by `LEVEL6.FLAG-PROOFP-AUX`. Its expected exit status
is 44 with the exact success marker. This diagnostic completed in
0.06 s. Standalone acceptance requires the separate ordered run and EOF.
[Source fixture](../../tools/milawa-bootstrap/level7-source-control.lsp) ·
[Upstream guard][split]

```sh
(
  cd "$milawa/ACL2/bootstrap/level7"
  status=0
  timeout --kill-after=6s 45s ../../acl2-images/level7-symmetry \
    < "$tools/level7-source-control.lsp" > "$scratch/control-source.log" || status=$?
  test "$status" -eq 44
  grep -q '^ :LEVEL7-CONTROL-GUARD-AND-LEVEL6-RECIPE-CHECKED$' "$scratch/control-source.log"
)
```

## Fidelity and Lean inventory

The Level 7 source dispatcher has one native branch
`CLAUSE.SPLIT-BLDR-OKP X ATBL` before fallback to
`LEVEL6.STEP-OKP X AXIOMS THMS ATBL`. The native guard checks the exact
four extras, natural limits, the nonempty proper clause's terms and
arities, its conclusion, and the ordered child conclusions produced
by the split. The guard is admitted at 9,337, the step dispatcher at
9,346, the mutual proof delegate at 9,351, and its proof and proof-list
entry points at 9,353 and 9,355. The wrapper is admitted at 9,385. The
compact reader compares the literal 9,389 statement with the standalone
kernel's `LOGIC.FIDELITY-CLAIM`. It is the formula asserting that if an
appeal is well formed and `LEVEL7.PROOFP` accepts it in the given
context, its conclusion is provable in that context. Actual installation
uses membership of this exact formula in already admitted theorems.
[Source dispatcher][checker] · [Guard][split] · [Standalone kernel][kernel]

The method inventory reads every original VERIFY proof and every DEFINE
termination root, checks the VERIFY conclusions, and visits each shared
appeal node once per file in preorder. The independent restricted Lean
boundary #6495 has the following Level 6 gaps for this suffix.
[Full method inventory](../../tools/milawa-bootstrap/level7-methods.tsv) ·
[Lean boundary][lean]

| Method or unsupported shape | Proof files | Distinct nodes per file, summed | First event | First preorder node |
| --- | ---: | ---: | ---: | ---: |
| `CLAUSE.SIMPLE-LIMSPLIT-BLDR` | 639 | 24,053 | 8,558 | 3 |
| `CLAUSE.FACTOR-BLDR` | 338 | 5,396 | 8,560 | 22 |
| `CLAUSE.SIMPLE-SPLIT-BLDR` conditional or double negation | 0 | 0 | — | — |
| Inherited `CLAUSE.LIMSPLIT-CUTOFF-BLDR-NICE` | 0 | 0 | — | — |

The first event's proof, `Proofs/level7/admit-clause.casesplit.proofs`,
has SHA-256
`c137185f3b413cf10c41318663b3f796ae042cb56a40e04e4d05d2e7e84927ef`.
The factor first appears in `Proofs/level7/thm-clause.casesplit-when-not-consp.proof`,
SHA-256 `4d26f8c97b5b4d2e2d187fb7b0b21d8b08729f2a721a9b2f098621306d191d2b`.
The inventory found zero simple-split appeals of any shape in the original
suffix. This census identifies the two native proof recipes needed first
for ordered Lean replay.

## Remaining bootstrap inventory

The pinned source declares separate images and exports for Levels 8,
9, 10 and 11 with 35, 30, 18 and 28 provisional targets respectively.
Each checker image loads its predecessor. Level 11 is the final checker
switch. The user image loads Level 11 and its `multiply.mpcert` target
exports `Proofs/user.events` without a further switch. This table is a
source inventory. Generation and standalone checking here stop at Level 7.
[Terminal inventory](../../tools/milawa-bootstrap/bootstrap-terminal.tsv) ·
[Pinned make graph][make] · [User export][user]

[first]: milawa-first-switch.md
[level6]: https://github.com/hiloopai/silmaril-lean/blob/4094f3f1e83b742565f24513033d95121b9467f4/docs/projects/milawa-level6-switch.md
[level6-positive]: https://github.com/hiloopai/silmaril-lean/pull/6402#issuecomment-7289044913
[handoff]: https://github.com/hiloopai/silmaril-lean/pull/6402#issuecomment-7287313409
[repairs]: https://github.com/hiloopai/silmaril-lean/blob/f883fd8e16b011524e6e91ab3aee3a1c7a7d15f6/docs/projects/milawa-level4-switch.md
[level3]: https://github.com/hiloopai/silmaril-lean/pull/5891
[lean]: https://github.com/hiloopai/silmaril-lean/blob/1873ea36d7c4baabd73734e10884bf66d91b3949/docs/projects/milawa-lean-level6-switch.md
[make]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/Makefile
[export]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level7/level7.lisp
[limlift]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level7/limlift.lisp
[checker]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level7.lisp
[split]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/split-bldr.lisp#L250-L271
[kernel]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp
[user]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/user/multiply.lisp
