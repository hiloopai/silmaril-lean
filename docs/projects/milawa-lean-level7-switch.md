# Restricted native Level 7 switch

This opt-in slice binds source SWITCH **9,390** to the exact Level 7
fidelity VERIFY at **9,389** under the live Level 6 checker. The scope
is the native scalar, no-lift, trivial-clause branch of
`CLAUSE.SPLIT-BLDR` and the checked Level 6 fallback.
The source reconstruction is #6508 at
`b76e1353988e618d4d1622fb9a38fac44a1292d6`. The Lean predecessor is
#6568 at `05e72fbcd2098376ea3cd560426ca18edbf7a77a`.
[Standalone export][reference] · [Lean predecessor][parent]

## Admission contract

The source adds one native branch. It calls
`CLAUSE.SPLIT-BLDR-OKP X ATBL` and otherwise delegates to
`LEVEL6.STEP-OKP X AXIOMS THMS ATBL`. The flag definition checks the
current appeal followed by its ordered children. Its two entry points
specialize the flag to PROOF and LIST. The wrapper keeps the exact six
axiom and 41 theorem membership tests, the `MAPP` test, and
`NOT/1`, `EQUAL/2`, `IFF/2` and `IF/3`. The typed arity table
supplies the map shape. The pinned DEFINEs bind the actual admitted
bodies, formal lists and arities in live history. Lean separately
constructs the wrapper, dispatch, recursion, delegates, recognizer and
predecessor fallback bodies and compares them structurally.
[Source checker][checker] · [Lean binding](../../opt-in/milawa/Silmaril/Logic/Milawa/SixthSwitch/Source/Defs.lean)

| Definition | Original event |
| --- | ---: |
| `CLAUSE.SPLIT` | 9,089 |
| `CLAUSE.SPLIT-BLDR-OKP` | 9,337 |
| `LEVEL7.STEP-OKP` | 9,346 |
| `LEVEL7.FLAG-PROOFP-AUX` | 9,351 |
| `LEVEL7.PROOFP-AUX` | 9,353 |
| `LEVEL7.PROOF-LISTP-AUX` | 9,355 |
| `LEVEL7.PROOFP` | 9,385 |
| `LEVEL6.STEP-OKP` | 8,513 |

The [14 DEFINE pins](../../tools/milawa/level7-definitions.tsv) also
cover the split, cleaning, obvious-term and clause-formula definitions
used by the restricted branch. The TSV SHA-256 is
`9cbb8f2ffe6e156992c63270d214703c3155da7feb5c71806f0c06dc62b0e1c1`.
The command hashes use their original trailing LF.

| Event | Command SHA-256 | Proof SHA-256 |
| --- | --- | --- |
| 9,389 VERIFY | `76a81d90207c6e13bd7add8ae10455def110f41273aabb46c88d3e28779822ca` | `d546a49240ea5fa1adc97ab505d1a52e2578bb59974f390b7ea44450f55f94b7` |
| 9,390 SWITCH | `1c5e24066ede1cf11a0ced86c9f3baa9544189debb696232bfac8ff91711a822` | — |
| 9,391 isolated VERIFY | `648a1e458cf649c7a3380488f633fe7bae37e25071586dc7a96b743abd3c5f28` | `448a79dfacf9c5c04d9029123768c02f2871b1b84cdbbd5a3a43f31842a50f4c` |

The repaired ordered stream through SWITCH has SHA-256
`766b5f7440028227454b75b93931f301ac5abbd5bf3123822112d6db6698c6c6`.
Appending the isolated control gives
`3c2bddb166014b544e1f76802840176f83ffe0ebb39f77a2abbfe49b379c3c23`.

The first row requires exactly `Staged.fidelity "LEVEL7.PROOFP"`,
the exact named VERIFY header, and its original proof path. A receipt
is constructed only when Level 6 checks that graph in its input
context and admits the theorem. The omission control evaluates the
original SWITCH in the immediately preceding state. Installation
requires the receipt, the formula in the actual theorem list, the
checker definitions and the wrapper gate. The history is the same on
both sides of SWITCH. The identical isolated appeal is checked under
both versions in the post-fidelity context and is kept out of the
ordered source history.
[Authorization and derivability theorems](../../opt-in/milawa/Silmaril/Logic/Milawa/SixthSwitch/Thms.lean)

## Checked native split recipe

The source recognizer requires four extras in order, two natural
limits, a proper nonempty clause with valid term arities, the exact
clause formula and exactly the ordered residual clause formulas as
subproof conclusions. The implemented slice uses a NIL lift flag,
split limit zero, and a clause made of variables and quotes containing
at least one non-NIL quote. The natural lift limit is ignored with
the NIL flag. The source simple splitter reverses this scalar frontier
and cleaning removes it as obvious, giving zero expected children.

The native checker emits the inherited obvious-term proof of the
quoted literal. For a longer clause it emits the checked generic-subset
recipe from that unit literal to the original ordered disjunction.
Each emitted node goes through the prior checked graph pipeline.
The theorem gives baseline derivability at the original formula in the
existing contextual model, including its primitive evaluation and
induction assumptions. General correspondence to the full evaluator,
lift-enabled, bounded-split, structured-literal and residual-clause
arms, and later checker stages through Level 11 remain open.
[Source split guard][split-guard] · [Source cleaning][clean] · [Native graph](../../opt-in/milawa/Silmaril/Logic/Milawa/Level7/Defs.lean)

## Reproduce

Prepare the local pinned ACL2 tree and audits for Levels 4–7 as in the
source reference. Point `TMPDIR` at an external scratch filesystem with
space for the source checkout and about 3 GiB of staged replay files. The
public command starts from the pinned seed, checks every ordered proof,
and passes the live Level 6 state straight to the 9,389–9,391 tail.
The seed section uses the existing checked DAG engine on the baseline
grammar to preserve explicit source sharing. Candidate records for the
first switch use their existing exact DEFINE and fidelity receipt checks.
The two explicit path repairs at 5,722–5,723 remain in the replay
stream. The missing literal path at 5,722 is a separate source result.
[Earlier repairs][repairs]

```sh
lake --no-cache build --wfail SilmarilMilawa milawa-admission
TMPDIR="$scratch" python3 -I tools/milawa/replay.py --reconstructed "$milawa" \
  --level4-audit "$audit4" --level5-audit "$audit5" \
  --level6-audit "$audit6" --level7-audit "$audit7" --sixth-switch
```

The native control needs no external recipe. For predecessor history
the pinned source image supplies untrusted Level 6 candidate graphs.
Each supported node and premise reference is checked in Lean, as in
#6568. The native theorem and live installation consume no snapshot
or previously projected receipt. The separate [standalone replay][standalone]
accepted the exact export and isolated control through EOF.

## Verified results

The fresh-seed Lean run exited 0 after 3,163.32 s. An independent
comparison matched all 9,390 ordered event numbers, kinds and names
and the isolated control at 9,391 against the pinned stream. The
measured executable was a diagnostic build of the same
`--sixth-switch` checking path. The tail took 96 ms after input reads.

| Case | Observed result |
| --- | --- |
| Original fidelity VERIFY at 9,389 | Accepted by the live Level 6 checker |
| Omit only fidelity from SWITCH input | Rejected in the live state through 9,388 |
| Original SWITCH at 9,390 | Installed the restricted native Level 7 checker |
| Identical isolated appeal with Level 6 | Rejected in the post-fidelity context |
| Identical isolated appeal with Level 7 | Accepted with a checked baseline witness in the same context |

The trace SHA-256 is
`e077113729bfe92d342018fbf9ab3bc708c3b9c2aba377be6b6eae2a4f06330f`.
Combined watchdog samples peaked at 15,341,260,800 bytes of process-group
RSS and 9,674,052,096 bytes of source and scratch disk use. The wall
cap was extended from 2,400 to 3,400 s during the same live process.
The 40 GiB address-space cap, 48 GiB sampled RSS limit, 20 GiB disk
allocation limit and 400 GiB free-space floor applied throughout.

The warnings-strict Lean build and 19 ACL2 differential cases pass.
These compare source-positive additional arms with explicit Lean
rejection and exercise ordered clauses, malformed shapes, unsupported
limits and wrong arities or children. Destructive fixtures change all
14 pinned definitions, the candidate arity, fallback, switch, and
baseline context. A context containing the formula without a checked
fidelity receipt also fails. The five theorem audits use only
`propext`, `Classical.choice` and `Quot.sound`.
The local repository-wide `make check` reached compilation before its
65 s cap. The predecessor's 30 differential and 10 destructive cases
and the layout check passed separately.
[Source fixtures](../../tests/milawa/level7-reference.lsp) ·
[Lean checks](../../tests/milawa/SixthSwitch.lean)

```sh
python3 -I tools/milawa/check_level7.py "$milawa" "$audit7"
```

The Level 8 source inventory has 35 provisional targets and the
`level8-symmetry` image depends on `level7-symmetry`. The last
declared checker switch is Level 11, followed by the user export.
[Terminal source inventory][terminal]

[reference]: https://github.com/hiloopai/silmaril-lean/blob/b76e1353988e618d4d1622fb9a38fac44a1292d6/docs/projects/milawa-level7-switch.md
[parent]: https://github.com/hiloopai/silmaril-lean/blob/05e72fbcd2098376ea3cd560426ca18edbf7a77a/docs/projects/milawa-lean-level7-fidelity.md
[standalone]: https://github.com/hiloopai/silmaril-lean/pull/6508#issuecomment-7292452146
[terminal]: https://github.com/hiloopai/silmaril-lean/blob/b76e1353988e618d4d1622fb9a38fac44a1292d6/tools/milawa-bootstrap/bootstrap-terminal.tsv
[repairs]: https://github.com/hiloopai/silmaril-lean/blob/f883fd8e16b011524e6e91ab3aee3a1c7a7d15f6/docs/projects/milawa-level4-switch.md
[checker]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level7.lisp
[split-guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/split-bldr.lisp#L250-L271
[clean]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/clean-clauses.lisp#L1453
