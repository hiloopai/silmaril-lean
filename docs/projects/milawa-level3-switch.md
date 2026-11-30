# Milawa’s Level 3 checker switch

The ACL2 8.7 reconstruction adds 1,046 events after the [pinned Level 2
reference][previous]. The three predecessor stages retain their order and
all 4,612 events. Level 3 adds 230 DEFINEs, 815 VERIFYs and one SWITCH. The
fidelity VERIFY is event 5,657 and `(SWITCH LEVEL3.PROOFP)` is event 5,658.
This is a source reconstruction from ACL2 commit
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`. Acquisition of the original
historical switch corpus remains unresolved. [Level 3 generator][source]

## Reproduce in scratch

Use the [pinned runtime and initial generation steps][initial] to obtain
a local ACL2 checkout and a checked Level 2 replay directory. The Level 3
driver reuses the same SBCL executable, core checksums and standalone Milawa
kernel. It adds no external downloads. Run it from the Silmaril checkout.

```sh
tools="$PWD/tools/milawa-bootstrap"
generated=$(mktemp -d)
checked_level2=$(mktemp -d)
generated_level3=$(mktemp -d)
checked_level3=$(mktemp -d)
python3 -B "$tools/first_switch.py" generate "$generated" --jobs 6
milawa="$generated/acl2-bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa"
python3 -B "$tools/first_switch.py" replay "$milawa" "$checked_level2"
python3 -B "$tools/level3.py" generate "$milawa" "$generated_level3" --jobs 6
python3 -B "$tools/level3.py" replay "$milawa" "$checked_level3" \
  --checked-level2 "$checked_level2"
```

The Level 3 generator runs
`make SHELL=/bin/bash ACL2=<absolute-path-to-saved_acl2> -j6 acl2-images/level3-symmetry`
in `books/projects/milawa/ACL2`, then runs make on all ten
`bootstrap/level3/*.mpcert` targets reported by `Makefile-pdeps`.
The driver checks the Level 2 byte manifest before and after generation.
Use its `audit` command with the same `milawa` path and a separate empty
directory to emit the cumulative manifest and streams without executing the
checker. [Upstream make rules][make]

Pass a trusted local output of `first_switch.py replay` as
`--checked-level2`. The successor image was saved after SWITCH and before
the synthetic appeal in the Level 2 run. It carries the exact accepted
axioms, theorems, arity table and function definitions from the full ordered
history. The new driver compares the previous run’s manifest and event
stream to the Level 2 pins, checks the logged handoff, and records the loaded
image’s SHA-256. The image itself is an executable local checkpoint and
inherits trust from the run that produced it.

The standalone kernel checks the first 1,044 Level 3 records with
`LEVEL2.PROOFP` and saves a checkpoint before fidelity. Two fresh processes
restore that checkpoint. One checks the fidelity VERIFY and SWITCH and saves
the Level 3 successor. The other omits only the fidelity VERIFY and stops at
the switch. The separate control appeal
`(BUILD.REFLEXIVITY (PEQUAL* X X))` has no subproofs or extras. The saved
Level 2 predecessor rejects it and the Level 3 successor accepts it.
FINISH saves a checkpoint at the current display index without adding a
logical event. [Standalone checkpoint and switch][kernel] ·
[Reflexivity derivation][reflexivity]

| Case | Standalone verdict |
| --- | --- |
| Fidelity and switch | `5657> VERIFY INSTALL-NEW-PROOFP-LEVEL3.PROOFP`, then `5658 > SWITCH LEVEL3.PROOFP`, exit 0 after FINISH |
| Fidelity removed | `5657 > SWITCH LEVEL3.PROOFP`, then `The fidelity claim has not been proven`, exit 1 |
| Isolated reflexivity on Level 2 | `5657> VERIFY REFLEXIVITY-CONTROL`, then `The proof was rejected`, exit 1 |
| Isolated reflexivity on Level 3 | `5659> VERIFY REFLEXIVITY-CONTROL`, then `All commands have been accepted.`, exit 0 |

## Byte reference and growth

The [incremental manifest][manifest] covers 1,046 files. Appending it to the
Level 2 manifest and sorting by path gives 5,659 files totaling
1,971,876,079 bytes. The control is constructed in the replay workspace.
The cumulative negative stream removes the fidelity VERIFY at 5,657 and
keeps every other logical record in order. [Stream and control pins][pins]

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| `Proofs/level3.events` | 723,033 | `d0a0da8e85b1cfb189c02e74ff37327d1b55803f6c3d4f32fef4d6b0bbead57c` |
| `Proofs/level3/thm-install-new-proofp-level3.proofp.proof` | 9,599 | `cea8e5f648c499940be7ab8020e162b14f8beeddaf7e4e9ac99cb95007483dab` |
| Incremental manifest | 143,756 | `d0d1cecf76aa33abcdb652abba54a6c5e92f1d581894e150430bd491a5249a33` |
| Cumulative `manifest.tsv` | 750,145 | `c97114d950b43c348c4793f35e01565f9b2e0526b9a32eafaaa3b45f89d0ebc7` |
| `through-level3.events` | 2,083,823 | `1a57eeae63ddbd12de28cc951d8f39112717114a2812e171b405acdb02717f29` |
| `through-level3-missing-fidelity.events` | 2,083,525 | `61f52bbe2a9ed3dbae0d4f710651a36858a2e8fc717ad1f86ed6ee2d77a280f5` |

Per-stage sizes use the referenced files only. Compressed sizes come from
streaming a sorted manifest path list into GNU tar with fixed mtime and
ownership, then `gzip -n -1` and `wc -c`. No compressed corpus file is
created. The historical 542 MB benchmark download used an inline
representation and a different compression format. [Archived benchmark][bench]

| Stage | Events excluding FINISH | Referenced bytes | Streamed tar.gz bytes |
| --- | ---: | ---: | ---: |
| Utilities | 1,792 | 587,406,548 | 162,748,769 |
| Logic | 2,218 | 974,191,561 | 263,545,492 |
| Level 2 | 602 | 205,414,073 | 56,202,685 |
| Level 3 | 1,046 | 204,863,897 | 57,831,798 |

The measured sandbox budget was an 18-core CPU quota, 218,142,486,528 bytes
of cgroup memory with no swap, and 532,312,948,736 bytes free on the shared
overlay at the start. Level 3 generation with six jobs took 284 seconds
and reached 11,105,529,856 bytes of sampled process-group RSS. The
5,889,908,224-byte sampled workspace peak includes the ACL2 tree, predecessor
proofs and images. The investigation disabled core dumps, enforced a 2 GiB
per-file limit, and sampled for a workspace stop at 20 GiB, a filesystem floor
of 400 GiB and a process-group RSS stop at 48 GiB. Six Level 2 books had
suggested a rough 342 MB extrapolation for ten Level 3 books.
The measured 205 MB illustrates the limits of extrapolation by book count.

## Fidelity contract

The serialized fidelity proof has depth 46 and 211 distinct appeal nodes.
Its decoded conclusion matches the generated VERIFY and the pinned kernel’s
fidelity constructor for `LEVEL3.PROOFP`.

```lisp
(POR* (PEQUAL* (LOGIC.APPEALP X) (QUOTE NIL))
      (POR* (PEQUAL* (LEVEL3.PROOFP X AXIOMS THMS ATBL) (QUOTE NIL))
            (PNOT* (PEQUAL* (LOGIC.PROVABLEP (LOGIC.CONCLUSION X)
                                            AXIOMS THMS ATBL)
                           (QUOTE NIL)))))
```

The VERIFY is checked with `LEVEL2.PROOFP`. SWITCH requires this exact
formula in the admitted theorem list. The fidelity implication still
targets baseline derivability. The new checker’s wrapper requires five
axiom memberships, nineteen theorem memberships and the arities
`NOT/1`, `EQUAL/2`, `IFF/2` and `IF/3`. Its auxiliary step checker
adds 56 method branches and falls back to Level 2. A Lean implementation
needs to preserve the admission and evaluator invariant across the ordered
prefix, including those wrapper gates and the link from the candidate’s
executable body to the verified object-language claim.
[Level 3 checker definitions][level3] · [Switch implementation][install]

## Verification scope

Two local ACL2 checkouts regenerated byte-identical Level 3 manifests and
streams. The `level3.py` driver accepted the switch and produced the
expected fidelity-deletion and isolated-appeal verdicts from the accepted
Level 2 checkpoint documented in the preceding PR. The Level 3 proof prefix
took 26m15s in that run. An audit of a copy of the Level 3 event index with
one byte appended rejected it before emitting a replay stream. The
independent base-to-Level-2 recheck also reached the accepted successor.
Continuing from that fresh checkpoint reproduced the switch and all control
verdicts with an identical cumulative manifest and event streams.

[previous]: https://github.com/hiloopai/silmaril-lean/blob/150ddd042934663a7f4b5ef5f190686e10545e13/docs/projects/milawa-first-switch.md
[initial]: milawa-first-switch.md#reproduce
[manifest]: ../../tools/milawa-bootstrap/level3-reference.tsv
[pins]: ../../tools/milawa-bootstrap/level3.json
[source]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level3/level3.lisp#L125-L136
[make]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/Makefile#L159-L180
[kernel]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L1959-L1995
[reflexivity]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/pequal.lisp#L42-L46
[bench]: https://web.archive.org/web/20160424193800id_/http://www.cs.utexas.edu/~jared/milawa/jitawa-core/readme.html
[level3]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level3.lisp
[install]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/interface/core.lisp#L1460-L1550
