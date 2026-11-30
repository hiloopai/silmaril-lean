# Milawa Level 5 standalone reference

This reference reconstructs `SWITCH LEVEL5.PROOFP` from ACL2 8.7 at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`. It extends the checked
6,823-event Level 4 history from [#6137][base]. The original historical
download and binary provenance remain unresolved. The driver uses the pinned
standalone source and SBCL from the [first switch][first]. Generated proofs,
event streams and executables stay in scratch.

The Level 5 suffix has 196 DEFINEs, 1,079 VERIFYs and one SWITCH.
All 1,275 proof paths in the suffix exist at their literal names after
certification. The two repaired Level 4 records retain the explicit paths
from #6137. The cumulative logical history ends at event 8,099.

## Generation and audit

Follow the [Level 4 guide][level4] through generation and context. It yields
a populated `books/projects/milawa` directory and the two checked Level 4
context appeals. The Level 5 driver rechecks all predecessor bytes, makes
`acl2-images/level5-symmetry` using the Level 4 image and top book, then builds
the 35 listed provisional targets. The top Level 5 book emits
`Proofs/level5.events` in include order. The ACL2 generation image supplies
the source proof search. After `%qed-install` the book selects higher-level
builders and sets a split limit for subsequent generation. The standalone
stream records the fidelity VERIFY and checker SWITCH, followed by FINISH.

```sh
tools="$PWD/tools/milawa-bootstrap"
scratch=$(mktemp -d)
milawa=/absolute/path/to/books/projects/milawa
context=/absolute/path/to/level4-context
ulimit -c 0
ulimit -f 2097152  # 2 GiB per file in Bash outside POSIX mode
/usr/bin/time -v timeout --kill-after=8s 60m \
  python3 -B "$tools/level5.py" generate "$milawa" "$scratch/build" \
  --context "$context" --jobs 7
python3 -B "$tools/level5.py" audit "$milawa" "$scratch/audit" --context "$context"
```

The driver uses `make SHELL=/bin/bash ACL2=<absolute-path-to-saved_acl2>`
from `books/projects/milawa/ACL2`. Make regenerates its dependency files
before checking targets. The driver checks the listed targets and sorts the
prerequisite names within each row because the scanner can emit them in
different orders. Reuse the same external checkout
for a bounded retry. For a single unfinished book, use the same make
invocation with `-j1 bootstrap/level5/<book>.mpcert`. Keep the generated
source checkout on the same filesystem while monitoring free space. The
top book can emit a complete index while other targets are still writing
its proofs. Wait for all 35 certifications before auditing literal paths.

Seven-job generation from the audited Level 4 products took **23m 15s**.
Sampled peak group RSS was 16,060,551,168 bytes and the allocated footprint
peaked at 7,320,334,848 bytes including the ACL2 checkout and predecessor
products. The sandbox had 18 CPU slots, 203 GiB RAM and about 473 GiB free.
The run used a 60-minute wall cap, a 20 GiB checkout and scratch limit,
a 400 GiB free-space floor, a 48 GiB group RSS limit and the per-file cap
above. Reserve at least 24 GiB of RAM and 20 GiB of scratch for the
seven-job build and reduce the job count on a smaller host.

[Source SHA-256 manifest](../../tools/milawa-bootstrap/level5-sources.tsv) ·
[Ordered make targets and prerequisites](../../tools/milawa-bootstrap/level5-dependencies.tsv) ·
[Top book and source include order][export] · [Image recipe][image]

## Standalone replay

The positive path builds a fresh standalone base from pinned `milawa.lsp`
and checks every logical event through the switch, followed by the isolated
appeal. Exporter `FINISH` commands are omitted. This run reaches EOF in one
checker process. The cumulative literal stream begins with the literal
Level 4 records. Its earlier failure is at 5,722 as established in
[#6137][base]. The positive and control streams explicitly use #6137's two
path repairs at 5,722–5,723 and retain all original commands in order.

```sh
/usr/bin/time -v timeout --kill-after=8s 180m \
  python3 -B "$tools/level5.py" replay "$milawa" "$scratch/positive" \
  --context "$context" --case positive
```

The literal probe and negative controls can start at the base or independently
restore the same trusted local Level 3 successor from [the checked replay][level3].
Each still checks every intervening event up to its verdict. The driver checks the predecessor
stream and logged switch and records the image SHA-256. The image's trust
comes from the accepted local run that created it. Copies of an untrusted
image and log are insufficient provenance.

```sh
checked_level3=/absolute/path/to/checked-level3
for case in literal missing-fidelity predecessor-control; do
  /usr/bin/time -v timeout --kill-after=8s 150m \
    python3 -B "$tools/level5.py" replay "$milawa" "$scratch/$case" \
    --context "$context" --case "$case" --checked-level3 "$checked_level3"
done
```

The literal probe ends its input at the known missing path at 5,722.
The full cumulative literal stream is also emitted by `audit`.
The missing-fidelity case removes one record, the final VERIFY. The
predecessor-control case retains that VERIFY and replaces the switch with the
same control checked by the successor. Both verdicts for the control thus
use the same theory and differ in the active checker. The appeal is
`BUILD.LAMBDA-PEQUAL-BY-ARGS` with zero formals, zero actuals and no
subappeals. It proves
`(PEQUAL* ((LAMBDA NIL (QUOTE T))) ((LAMBDA NIL (QUOTE T))))`.
The extras are `(NIL (QUOTE T))`. The pinned source guard requires
the supplied body and formals, equal ordered lengths of the subproofs
and formals, and the exact pair of reconstructed lambdas. The same conclusion
has a baseline proof by instantiation of the reflexivity axiom. [Lambda builder][lambda]

| Case | Standalone verdict required by the driver |
| --- | --- |
| Literal path | DEFINE at 5,722 fails opening the absent Level 4 proof |
| Positive | Event 8,098 fidelity VERIFY, 8,099 SWITCH, 8,100 control, successful EOF |
| Missing fidelity | At 8,098, `SWITCH LEVEL5.PROOFP` fails with `The fidelity claim has not been proven` |
| Predecessor control | At 8,099, the identical control fails with `The proof was rejected` |

## Ordered records and digests

The first Level 5 record is `DEFINE RW.HYPBOXP` at 6,824. The dispatcher,
flag, proof delegate, list delegate and wrapper DEFINEs occur at 8,055,
8,060, 8,062, 8,064 and 8,094 respectively. The audit writes
`level5-event-order.tsv` with the command digest, proof path and proof digest
for every original suffix record. Command digests include the trailing LF.
The stage manifest covers 1,276 files and 188,395,358 bytes. A streamed
normalized GNU tar with `gzip -n -1` was 49,257,222 bytes. The cumulative
manifest covers 8,100 files and 2,450,449,630 bytes. [Stage manifest][manifest] ·
[All stream and manifest pins][pins]

| Artifact | SHA-256 |
| --- | --- |
| Raw `Proofs/level5.events` | `b7e57198d2593746a88e8040b0f2bda1464f8e0fcaabd9db7f826494281e3c92` |
| Level 5 order TSV | `f81f59802471b355f9ebaa8082203f2884faadacd7023fd52c6f606d24fb7217` |
| Level 5 manifest | `05fe606071790c71c7809e5366d7dd9abac638598419d46ddb30e7784f4a35c2` |
| Cumulative manifest | `accf36e099eacc364ab4016e31473deac2df8ef6d5e687a49faa11cc1e653b0c` |
| Cumulative literal commands | `13b8fb713a06e00779c2ab1c66cad946c99474a624d32a26c5694445730bc9dd` |
| Cumulative commands with explicit Level 4 repairs | `1d2a817aadb15fe3b06dd36c9ac4c4ec74332e04977d80ce9f7c3eb7ad13472d` |
| Fidelity command | `1c791dc33190c4e699014c5efd48d7c02f68366dfd149a239b1e001afeb98fe2` |
| Fidelity proof | `3ad43213a0fde654e90f7258778177870c1be947e887ee2fdf15ba7db5a08870` |
| SWITCH command | `6fc27492d70cc0a8be7eb4b6b7dce77dd4c18a61c1a1a6424047e2c4bbeef6f4` |
| Isolated control proof | `e9fc6adf9ae5d716f23c6d162f05ff9ec261ef041fce64929301fb2b5e7bbac1` |

## Transition contract

The exact VERIFY conclusion is the kernel's fidelity formula.

```lisp
(POR* (PEQUAL* (LOGIC.APPEALP X) (QUOTE NIL))
      (POR* (PEQUAL* (LEVEL5.PROOFP X AXIOMS THMS ATBL) (QUOTE NIL))
            (PNOT* (PEQUAL* (LOGIC.PROVABLEP (LOGIC.CONCLUSION X)
                                            AXIOMS THMS ATBL)
                           (QUOTE NIL)))))
```

Level 4 checks the appeal's exact formula. On success VERIFY adds that
formula to the theorem list. SWITCH constructs it from the candidate name,
looks up the formula and then updates the active checker. Level 5 adds 25
ordered methods before its Level 4 fallback. The three clause updates pass
`X` to their recognizers. The other 22 pass `X ATBL`. The wrapper checks
six axiom and 40 theorem memberships, then requires a map and the
arities `NOT/1`, `EQUAL/2`, `IFF/2` and `IF/3` before calling the
recursive proof delegate. The proof-list
delegate uses the other flag of the same shared recursion. The soundness
target is baseline `LOGIC.PROVABLEP`. [Standalone switch][kernel] ·
[Source definition][checker] · [Dispatcher inventory](../../tools/milawa-bootstrap/level5-dispatcher.tsv)

## Inspect the proof-method uses

The inventory uses the pinned standalone compact reader on the unmodified
Level 5 suffix. It traverses actual appeal nodes from the theorem proof
and the ordered termination proof roots. It counts each shared graph node
once per file, in first-visit preorder. It also compares the decoded
fidelity proof conclusion, the VERIFY formula and the formula constructed
by the standalone kernel. The inventory is a file and shape check.
Standalone verification supplies the proof acceptance result.

```sh
python3 -B "$tools/level5.py" inventory "$milawa" "$scratch/inventory" --context "$context"
```

| Method outside the [restricted Lean Level 4 slice][lean4] | Proof files | Distinct nodes per file, summed |
| --- | ---: | ---: |
| `CLAUSE.LIMSPLIT-CUTOFF-BLDR-NICE` | 0 | 0 |
| `RW.COMPILE-CREWRITE-RULE-TRACE-LEM1` | 0 | 0 |
| `RW.COMPILE-CREWRITE-RULE-TRACE-LEM2` | 0 | 0 |
| `CLAUSE.PROVE-ARBITRARY-FORMULA-FROM-ITS-CLAUSE` | 300 | 4,319 |

The inverse clause compiler first occurs at 6,854, `DEFINE RW.HYPBOX-LISTP`,
in the first distinct appeal node of `Proofs/level5/admit-rw.hypbox-listp.proofs`.
The command SHA-256 is
`4bcd34a87095f45836f3554a40a39f4ff2a245d84e00c8a03aa881b3e55272b2`
and the proof SHA-256 is
`33b20ab98801e70ab7a1d0d2c82b1f07a02d183c8d002237440f3dba4a17e24e`.
The generated `level5-unsupported-uses.tsv` lists every affected event and
its first preorder position.

## Run evidence

The fresh standalone checker accepted fidelity at 8,098, switched to
`LEVEL5.PROOFP` at 8,099, accepted the nullary-lambda appeal at 8,100 and
exited successfully at EOF. It took **2h 14m 04s**, with 1,193,144,320 bytes
of sampled peak group RSS. The Level 5 records accounted for 2,426.24
seconds of kernel command time. The kernel received the already pinned
Level 4 prefix while certification ran. The audited suffix followed it on
the same input pipe, with no image save or restart. The complete logged
order matched the pinned input through event 8,100.

The source guard and wrapper also agreed on the before and after cases.
The successor rejected a mutation that changed only the constant in the
extras. The baseline checker accepted the axiom and instantiation witness.
In clean scratch, the public generation command reused the completed
certificates and produced the same manifests. The public inventory also
reproduced its output byte for byte. In bounded 40-second CLI smokes, the
fresh positive process reached event 804 and the process started from the
checked Level 3 image reached 5,728.
An independent literal-path run from the checked Level 3 image failed at
5,722 in 4.36 seconds, matching #6137. The public literal probe independently
reproduced the same failure in 4.29 seconds of checker time. The omission control accepted every
intervening record from that image and failed at 8,098 with the expected
missing-fidelity error. It took 82m 46s with 894,177,280 bytes of sampled peak
group RSS. The predecessor control accepted the fidelity VERIFY and then
rejected the isolated appeal under Level 4 at 8,099. It took 82m 52s with
894,861,312 bytes of sampled peak group RSS. Both control traces matched their
complete input suffixes from event 5,659. The controls used separate checker
processes started from the same locally verified Level 3 checkpoint.

[first]: milawa-first-switch.md
[level3]: milawa-level3-switch.md
[level4]: milawa-level4-switch.md
[manifest]: ../../tools/milawa-bootstrap/level5-reference.tsv
[pins]: ../../tools/milawa-bootstrap/level5.json
[base]: https://github.com/hiloopai/silmaril-lean/pull/6137
[lean4]: https://github.com/hiloopai/silmaril-lean/blob/df10540b50721bd0aaf6219a2d4c23746eb95662/docs/projects/milawa-lean-third-switch.md
[export]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level5/level5.lisp
[image]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level5/make-image.lsp
[kernel]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L1663-L1682
[checker]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level5.lisp
[lambda]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/lambda.lisp#L417-L454
