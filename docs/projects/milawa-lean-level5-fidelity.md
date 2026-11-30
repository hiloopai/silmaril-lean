# Lean replay to the Level 5 fidelity VERIFY

This opt-in slice extends [the checked Level 4 installation][lean4] with the
Level 5 source predecessor history from [the standalone reference][reference].
The linked replay accepted all 1,275 records, ending at the exact fidelity
VERIFY at 8,098 with Level 4 active. Its exact command, path and decoded
conclusion must match `INSTALL-NEW-PROOFP-LEVEL5.PROOFP` and the standalone
kernel's fidelity formula.

## Source coverage

The inverse clause guard in [the pinned compiler][compiler] requires zero
extras and exactly one appeal. That child's formula must be
`(PNOT* (PEQUAL* (compile F) (QUOTE NIL)))`. The source's singleton clause
uses the given order. Equality compiles to `(EQUAL lhs rhs)`, negation to
`(IF (compile F) (QUOTE NIL) (QUOTE T))`, and disjunction to
`(IF (compile left) (QUOTE T) (compile right))`.

The recipe builds the needed component of the [formula compiler][formula].
It starts with `F ∨ (compile F = NIL)`. Negation toggles the needed
component of its child, and disjunction uses both children with the same
polarity. Its graph steps use the exact equality and IF axioms and the
theorems already required by the Level 4 wrapper. The disjunction's two
multi-assoc expansions specialize to the ordered pair of disjuncts, using
commutation and checked disjoined expansion. Finally the graph commutes the
top disjunction and applies modus ponens 2 with the checked compiled-clause
proof as the first child.

The #6258 inventory queried the spellings `LEM1` and `LEM2`. The original
[dispatcher][dispatcher] calls the spellings `LEMMA1` and `LEMMA2`. The
corrected compact-reader scan finds an earlier dependency at 6,833.

| Method beyond the #6241 slice | First use | Files | Distinct nodes per file, summed |
| --- | ---: | ---: | ---: |
| `RW.COMPILE-CREWRITE-RULE-TRACE-LEMMA2` | 6,833 | 609 | 82,726 |
| `CLAUSE.PROVE-ARBITRARY-FORMULA-FROM-ITS-CLAUSE` | 6,854 | 300 | 4,319 |
| `RW.COMPILE-CREWRITE-RULE-TRACE-LEMMA1` | 6,871 | 18 | 41 |
| `CLAUSE.LIMSPLIT-CUTOFF-BLDR-NICE` | — | 0 | 0 |

The two [conditional trace rules][trace] decode their exact source extras.
The plain form takes a rule and substitution. The disjoined form first takes
the common formula. The [rewrite aggregate][rule] includes syntactic metadata,
ordered hypotheses, a binary equivalence, ordered sides, restrictions and
critical terms. The decoder validates the aggregate layout, force mode,
Boolean limit flag and natural limit. It preserves the cons-prefix semantics
of the source lists and the first binding of repeated substitution keys.
Rule sides, hypotheses, critical terms and substitution values must pass
the arity checks. Restrictions are checked for term syntax, as in the source.
The common disjunct must match every child and the output structurally.

Both trace recipes emit a theorem leaf for the exact source rule clause,
instantiate it by the recorded substitution, and use the existing theorem
`RW.CREWRITE-RULE-LEMMA` to convert each checked hypothesis in order. They
apply checked modus ponens in that order. The disjoined variant also expands
the instantiated clause under its common formula. The rule-clause membership
test is discharged by the baseline theorem leaf. Lean supports 33 of the
34 Level 4 dispatcher entries in this slice. The cutoff still fails closed
through both the decoder and the graph. The Level 3 fallback is unchanged.

## Exact inputs and proof contract

| Event | Command SHA-256 including LF | Proof SHA-256 |
| ---: | --- | --- |
| 6,833 VERIFY `FORCING-RW.HYPBOXP-OF-RW.HYPBOX` | `71a5ff8bb0c01c3ab3683d6a2fcf11ef03b30dec3ef9b214c9568325259b9c70` | `69ed23bc82441bde1ccbfc26ca905303382fc9821c20dd71d8a5c062387aec7b` |
| 6,854 DEFINE `RW.HYPBOX-LISTP` | `4bcd34a87095f45836f3554a40a39f4ff2a245d84e00c8a03aa881b3e55272b2` | `33b20ab98801e70ab7a1d0d2c82b1f07a02d183c8d002237440f3dba4a17e24e` |
| 8,098 VERIFY `INSTALL-NEW-PROOFP-LEVEL5.PROOFP` | `1c791dc33190c4e699014c5efd48d7c02f68366dfd149a239b1e001afeb98fe2` | `3ad43213a0fde654e90f7258778177870c1be947e887ee2fdf15ba7db5a08870` |

The driver starts with the exact #6137 repaired prefix and the #6258 suffix
at its literal Level 5 paths. The two path changes remain 5,722–5,723. The
cumulative literal stream still fails at the absent proof at 5,722. The
Level 5 manifest has SHA-256
`05fe606071790c71c7809e5366d7dd9abac638598419d46ddb30e7784f4a35c2`.
The optional staging command checks the raw event index, the ordered suffix
and the digest of every consumed proof.

Every emitted node enters the existing Level 3 and Level 2 proof graph
checker. A child index refers to an earlier exact proved formula. The final
ordered claims must equal the original ordered claims. Lean proves baseline
derivability for accepted VERIFYs and for each ordered DEFINE obligation in
the prepared arity context. Its fidelity theorem also establishes the exact
8,098 command and path. The proofs use only `propext`, `Classical.choice`
and `Quot.sound`. The model is relative to the admitted context and retains
the earlier baseline and ordinal assumptions. [Lean theorems](../../opt-in/milawa/Silmaril/Logic/Milawa/ThirdSwitch/Thms.lean)

## Reproduce

Use the pinned Lean toolchain, the local generated ACL2 tree and the local
#6137 and #6258 audit outputs. The public executable checks the entire
history from the seed, including all three earlier switches and their
controls. `--level5-through` also accepts an earlier boundary from 6,824
through 8,098.

```sh
lake --no-cache build --wfail SilmarilMilawa milawa-admission
python3 -I tools/milawa/check_level4.py "$milawa" "$audit4"
python3 -I tools/milawa/replay.py --reconstructed "$milawa" \
  --level4-audit "$audit4" --level5-audit "$audit5" --level5-through 8098
```

The measured run reuses the checked #6223 joins through 6,821. It rechecks
fidelity at 6,822 and the exact switch and controls at 6,823. Each range
projects the input from the pinned commands and checks every proof in that
range. The tool compares the checked end state with the structural projection
used to start the next range, including ordered arities, axioms, theorems,
definitions and model flags. A range is ordered evidence only after every
earlier range joined. State fingerprints are diagnostic.

## Checks and profiles

The 57 structurally linked ranges took 16m 36s with eight workers. Every
worker had a 480-second wall bound and a 12 GiB address-space limit.
The largest per-worker peak RSS was 4,734,268 KiB at 7,448. The exact 8,098
VERIFY took 22 ms inside a 2.10-second range that peaked at 101,344 KiB.
The measured replay opens no input beyond 8,098.

The warnings-strict build, 319 Level 4 source differential cases, previous
Level 2 and Level 3 differentials and earlier Milawa regressions passed.
The additional source cases cover all three formula constructors, lambda
terms, repeated left disjuncts and substitution keys, malformed extras,
arity gates, missing rule theorems and hypothesis order. The cutoff control
still passes upstream and fails closed in Lean. The full sequential CLI was
smoke-tested to event 504 in a 45-second window.

At 6,854 the original DEFINE has two ordered termination roots and 98 source
appeal nodes. Level 4 lowering emits 240 nodes and Level 3 lowering emits
552. The linked run checks its exact bytes. The destructive tests reject a
root reorder, a missing inverse child, a non-NIL inverse payload and a
changed axiom leaf in the emitted recipe. The original roots still pass.

An isolated phase probe at 7,448 decoded 335,910 source nodes in 6.78 s.
Level 4 lowered them to 1,700,749 nodes in 6.23 s. Level 3 then lowered
to 6,337,187 nodes in 12.06 s. The 110-second probe expired during baseline
graph checking. Before moving the old array size calculation ahead of the
recipe call, the 45-second probe expired during Level 4 lowering. This
change lets Lean's runtime reuse the owned array backing storage. The
checked input, emitted nodes, and graph validation are the same. The full
ordered range at 7,448 completed in 419.58 s and 4,734,268 KiB peak RSS.

The synthetic scaling fixture uses one shared compiled-clause premise and
repeats a nested inverse conclusion as separate ordered roots. Every root
gets its own recipe and is checked.

| Inverse roots | Level 4 nodes | Level 4 lowering | Lower-level checking | Peak RSS |
| ---: | ---: | ---: | ---: | ---: |
| 128 | 3,457 | <1 ms | 26 ms | 70,976 KiB |
| 512 | 13,825 | 3 ms | 97 ms | 81,156 KiB |
| 2,048 | 55,297 | 12 ms | 390 ms | 93,368 KiB |

[lean4]: https://github.com/hiloopai/silmaril-lean/blob/df10540b50721bd0aaf6219a2d4c23746eb95662/docs/projects/milawa-lean-third-switch.md
[reference]: https://github.com/hiloopai/silmaril-lean/blob/9f5b7fa734930740b46aaa019005708bbdf8888b/docs/projects/milawa-level5-switch.md
[compiler]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/compiler.lisp#L70-L146
[formula]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/formula-compiler.lisp#L64-L199
[dispatcher]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level4.lisp#L97-L111
[trace]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-rule-compiler.lisp
[rule]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/rulep.lisp
