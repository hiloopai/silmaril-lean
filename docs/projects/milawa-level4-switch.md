# Milawa Level 4 reference reconstruction

The pinned ACL2 8.7 source reconstruction adds 1,165 logical events to the
5,658-event Level 3 prefix. The installed checker is `LEVEL4.PROOFP`.
The literal source export refers to two proof paths that provisional
certification leaves absent. The repaired stream retains both records in
place and changes only their proof-path arguments. Historical event bundles
and checker binaries remain unresolved as described in the first-switch
report. [First switch][first] · [Level 3][level3] · [Level 4 source][stage]

## Generate and audit

Use the runtime package and pinned source archive from the first-switch
instructions. Build the Level 2 and Level 3 sources with the existing opt-in
tools. This workflow needs Python 3.12 or later, the Debian 13 amd64 SBCL pinned
by `sources.json`, GNU Make, Bash, and the tools required by the upstream ACL2
build. Run from the Silmaril checkout. All generated inputs and logs live in
scratch. [Toolchain pins][first] · [Level 3 generation][level3]

```sh
tools="$PWD/tools/milawa-bootstrap"
scratch=$(mktemp -d)
python3 -B "$tools/first_switch.py" generate "$scratch/first" --jobs 6
milawa="$scratch/first/acl2-bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa"
python3 -B "$tools/level3.py" generate "$milawa" "$scratch/level3" --jobs 4
ulimit -c 0
ulimit -f 2097152  # 2 GiB per file in Bash outside POSIX mode
python3 -B "$tools/level4.py" generate "$milawa" "$scratch/level4" --jobs 4
python3 -B "$tools/level4.py" context "$milawa" "$scratch/context"
python3 -B "$tools/level4.py" audit "$milawa" "$scratch/audit" --context "$scratch/context"
```

The ACL2 archive SHA-256 is
`6e969759acc037bdcb07598179760df85a43308f074a45ef98e2dffb95385a77`.
The Level 4 generator verifies the Level 3 artifacts, builds
`acl2-images/level4-symmetry` and invokes the 18 provisional targets listed
by the generated `Makefile-pdeps`. To resume a checkout whose other targets
are complete, run the missing book on one CPU from the same checkout. The
recipe evaluates the source book again from the saved Level 4 generation
image. [ACL2 build rules][makefile] · [Provisional certification][pcert]

```sh
acl2root=$(cd "$milawa/../../.." && pwd)
(
  cd "$milawa/ACL2"
  export LC_ALL=C SBCL_HOME=/usr/lib/sbcl
  unset SBCL_USER_ARGS
  /usr/bin/time -v timeout --kill-after=8s 60m make SHELL=/bin/bash ACL2="$acl2root/saved_acl2" -j1 \
    bootstrap/level4/equal-by-args.mpcert
)
```

## Duplicate definition and proof provenance

The Level 3 `not.lisp` and Level 4 `clause-basics.lisp` both request
`%autoadmit definition-of-not`. The Level 4 certification image already
includes Level 3. Evaluating the original Level 4 book prefix in that image
reports the duplicate admission as `:REDUNDANT` and produces neither
Level 4 proof file. The local parts of the admission build the proof files.
The nonlocal parts record the DEFINE and VERIFY, including a filename derived
from the current source directory. The top-level include/export produces both
Level 4 path references. An independent export using the Level 4 top book's
imports through `clause-basics` reproduces the first 359 emitted records
byte for byte after line normalization. [Level 3 admission][not3] ·
[Level 4 duplicate][not4] · [Autoadmit expansion][auto] ·
[Proof and event recording][record] · [Exporter][export]

| Cumulative event | Literal proof path | Reconstructed proof bytes | SHA-256 of reconstructed proof |
| ---: | --- | ---: | --- |
| 5,722 | `Proofs/level4/admit-definition-of-not.proofs` | 2 | `2e38e77b22c314a449e91fafed92a43826ac6aa403ae6a8acb6cf58239fbaf5d` |
| 5,723 | `Proofs/level4/thm-definition-of-not.proof` | 287 | `39e9d1549d3500d956c86773316b7fb3112bb2a686ae949ddb37766e460d5abd` |

The same pinned source definition first occurs at events 5,544 and 5,545.
Those commands match the Level 4 records field for field apart from the
stage directory in their proof paths. `context` runs the Level 4 source
prefix with proof saving disabled for the source tree. It re-expands the
same duplicate admission with a local inert value-triple to distinguish
the encapsulate and exercise its local proof work. The termination obligation
list is empty. The tool calls the upstream proof builder, adapter and
serializer for the theorem appeal and checks its conclusion against the
actual emitted record. The active checker in this generation context is
Level 3. The reconstructed admission bytes match Level 3's. The Level 3
theorem appeal is 533 bytes, SHA-256
`06c2a6d9772ef0ba3c6556d616c01da9b2be77539e560412abfcd49a71ffccde`.
It starts with `BUILD.MODUS-PONENS` under the earlier proof representation.
The reconstructed appeal starts with `BUILD.NOT-NIL-FROM-T` and proves the
same formula. The Level 3 transition switches both `BUILD.NOT-NIL-FROM-T`
and `BUILD.EQUAL-FROM-PEQUAL` to their high-level builders before creating
the Level 4 generation image. [Definition source][definition] ·
[Level 3 builder switches][builders] · [Admission checks][admit]

The repaired commands name the new files explicitly in
`Proofs/level4-reconstructed/`. Replay exposes each external generated
stage directory at its same name in scratch. The two literal Level 4
paths stay absent. The kernel still opens and checks the proof input of each
duplicate. Its definition table permits an identical repeat, and its axiom
and theorem lists add each formula only once.
The three `equal-by-args.lisp` proofs at events 6,536–6,538
are ordinary upstream outputs at their literal paths. The source book
defines those claims in the same order, and its independent include
emits the same records. [Duplicate handling][defun] · [Admission checks][admit] ·
[Equal-by-args claims][args]

## Replay the ordered history

`replay` audits all proofs and builds a fresh base from pinned
`milawa.lsp` for each case. The stream starts with Utilities and Logic and
includes every logical event through the relevant boundary, in source
order. Exporter `FINISH` commands save and exit the runtime. The driver
omits them so there is no image handoff during replay. A successful
standalone process reaches EOF. [Standalone command loop][kernel]

```sh
for case in literal positive missing-fidelity predecessor-control; do
  python3 -B "$tools/level4.py" replay "$milawa" "$scratch/$case" \
    --context "$scratch/context" --case "$case"
done
```

Reserve at least 16 GiB of RAM and 20 GiB of scratch for the pinned build
and adjust the job count for the host. Use a separate CPU for each independent
replay case if running them concurrently.
The driver checks the upstream process exit and the relevant verdict lines.
Its own success includes a reproduced expected rejection.

| Case | Expected standalone evidence |
| --- | --- |
| Literal | Exit 1 opening the absent proof for DEFINE 5,722 |
| Repaired | VERIFY 6,822, SWITCH 6,823, then positive control at 6,824 and exit 0 |
| Missing fidelity | Exit 1 at SWITCH, now at 6,822, after removing exactly the one fidelity VERIFY |
| Predecessor control | Retain fidelity VERIFY 6,822, submit the same control before the switch, and observe exit 1 from Level 3 |

The isolated control has no subappeals. Its method is
`CLAUSE.STANDARDIZE-NEGATIVE-TERM-BLDR` and its conclusion is
`(PEQUAL* (NOT X) (NOT X))`. The Level 4 method checks that the lhs is
a well-formed negative term, and that the rhs is `NOT` applied to the
extracted guts. The two control runs have identical axioms, theorems, and
arities when they check the appeal. [Builder predicate][control] ·
[Level 4 dispatch][wrapper]

## Digests

The manifest contains the raw generated event index, the referenced
original-path proof files, and the two explicitly reconstructed proof
files, sorted by normalized path. The Level 4 manifest covers 1,165 files
and 290,178,193 bytes. The cumulative manifest covers 6,824 files and
2,262,054,272 bytes. The literal stream has two unresolved path references.
The audit emits streams and the cumulative manifest to scratch.
[Stage manifest](../../tools/milawa-bootstrap/level4-reference.tsv) ·
[Source and stream digests](../../tools/milawa-bootstrap/level4.json)

| Artifact | SHA-256 |
| --- | --- |
| Raw `Proofs/level4.events` | `1528c27fca1224455810d5c9c138da1235363ec1b566a875c4fb77ec8a3432b9` |
| Level 4 manifest | `8eabd58ce841d34a47c004db63ac9153c6d6e6423339f45d3b41b58adf1f6796` |
| Cumulative manifest through Level 4 | `a9a9aed9dbdbd958a1a323f7f7364c1fd58e0f8109e0a179c401c7cddae8ebc2` |
| Literal history through the requested switch | `1f4d4a03f1bb323d2a29c511d739ecf14f3c0e638f1771b2a35b74c8f83372e5` |
| Repaired history through the switch | `32b28e2a129dccc56d27044e0eae7979203f5b6e8baeb5025c105e1f1de85b35` |
| Repaired history with successor control | `be5b88ffb201d6e30c07a38c77235c70ef4bb81fa7debf8121398db44fe40b57` |
| Repaired history with fidelity omitted | `34d6b2590b48834c0cb00435dc1cda3d562f57027eb7edcd506f85378c29f88c` |
| Repaired history with predecessor control | `ccd5d566b54068feee7b9191936d346f95da48d6f10b94a02e42e72782d16443` |
| Fidelity appeal | `8fd467bfceb6b2ec340f162b4bb34868568228616b6670e2e450b2a6c1cf8eaa` |

## Transition contract

`LEVEL4.PROOFP(X, AXIOMS, THMS, ATBL)` checks six axiom memberships and
29 theorem memberships, then requires `NOT/1`, `EQUAL/2`, `IFF/2` and
`IF/3`. It checks each appeal node using the Level 4 step predicate and
recursively checks the subappeals with the same context. The step predicate
dispatches 34 methods and falls back to `LEVEL3.STEP-OKP`. Compared with
Level 3, the wrapper adds the `DEFINITION-OF-NOT` axiom and ten theorems
used by the additional clause, rewrite and evaluation methods.
[Predicate definitions][wrapper]

For every appeal and context, well-formedness as an appeal and acceptance
by the Level 4 checker must imply base `LOGIC.PROVABLEP` for its conclusion.
The standalone runtime constructs this fidelity formula from the function
name. In the verified files the resulting formula equals the exported
VERIFY target and the decoded appeal conclusion. The existing Level 3 checker
checks the fidelity appeal against the current axiom, theorem and arity
tables and records the formula on success. SWITCH checks that exact formula
for membership in the recorded theorems and sets the active checker. A
Lean replay needs this ordered state and exact formula-conclusion matching.
Proof search, export metadata and proof path repair supply inputs to the
kernel checks. [Soundness proof and install][install] ·
[Standalone fidelity check][fidelity] · [Standalone VERIFY][admit]

## Run evidence

The single-target restart of `equal-by-args.mpcert` completed in 11m 52s
with 3.49 GiB maximum RSS. It emitted all three missing proofs. The 1,160
file hashes from the earlier probe still match. The Level 4 stage has
170 DEFINEs, 994 VERIFYs and one SWITCH.

In four independent runs from the base kernel, the literal case reached
5,722 in 50m 28s, where the proof file was absent. The repaired case accepted
the switch and the isolated successor appeal in 93m 24s. The missing-fidelity
and predecessor-control cases both rejected at their expected commands in
about 93m 20s. The ordered command trace of each run matched its input up to
its verdict. The sweeps used one CPU per replay and sampled less than
1.2 GB RSS per process group.

Fresh scratch runs exercised the generation entry point against the completed
certificates, recomputed the two duplicate proofs in the pinned ACL2 image,
and audited all input digests. The public driver independently repeated the
positive replay from a clean scratch directory in 93m 25s. The successful
reference used the initial certification outputs plus the one-target
restart. The full Level 4 certification was exercised across those two runs.

[first]: milawa-first-switch.md
[level3]: milawa-level3-switch.md
[stage]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level4/level4.lisp
[makefile]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/Makefile#L175-L181
[pcert]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/interface/pcert.lisp#L79-L105
[not3]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level3/not.lisp#L40
[not4]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level4/clause-basics.lisp#L120-L121
[auto]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/interface/acl2-connection.lisp#L98-L125
[record]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/interface/core.lisp#L1023-L1061
[export]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/interface/core.lisp#L1621-L1664
[definition]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/not.lisp#L42-L46
[builders]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level3/level3.lisp#L163-L180
[args]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level4/equal-by-args.lisp#L189-L216
[kernel]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L1910-L1992
[control]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/basic-bldrs.lisp#L225-L248
[wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level4.lisp
[install]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level4/level4.lisp#L134-L143
[fidelity]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L1663-L1682
[defun]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L185-L200
[admit]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L1759-L1817
