# Fidelity-authorized restricted Level 3 switch in Lean

Event **5,657** verifies `INSTALL-NEW-PROOFP-LEVEL3.PROOFP` with Level 2
active. Event **5,658** is the original `(SWITCH LEVEL3.PROOFP)`. The
opt-in Lean replay installs a restricted native successor at that record.
It implements the five `PEQUAL*` reflexivity and commutation branches
and uses the existing Level 2 proof-graph fallback. The source contract
and reconstructed bytes are from [#5891 at `15c400b3`][reference]. The
ordered Lean replay builds on [#6201 at `e2436dec`][parent].

## Dispatcher and proof rules

The pinned `LEVEL3.STEP-OKP` has 56 ordered cases before
`(T (LEVEL2.STEP-OKP X AXIOMS THMS ATBL))`. Five are propositional, 13
are PEQUAL, 18 are EQUAL, two are IF, 15 are IFF and three are NOT.
Only the first two cases call their recognizers with `X` alone.
The other 54 pass `X` and `ATBL`. The recursive flag checker calls
that step dispatcher and checks the ordered subproofs. [Pinned dispatcher
and recursion][level3-book] · [Exact branch list in Lean](../../opt-in/milawa/Silmaril/Logic/Milawa/Level3/Defs.lean)

The five implemented methods are `BUILD.REFLEXIVITY`,
`BUILD.COMMUTE-PEQUAL`, `BUILD.DISJOINED-COMMUTE-PEQUAL`,
`BUILD.COMMUTE-NOT-PEQUAL` and `BUILD.DISJOINED-COMMUTE-NOT-PEQUAL`.
All have NIL extras. Reflexivity has no premises and checks equal terms
and the term arity table. The commutation methods use one premise,
require the exact PEQUAL polarity and reversed terms, and preserve the
left disjunct in the disjoined variants. Their source guards inspect
premise shape. Recursive proof checking validates the premises.

Reflexivity emits the baseline reflexivity axiom and an instantiation.
The commutation recipes use the exact commutativity theorem, instantiation
and the existing Level 2 propositional recipes. The positive same-term
cases use reflexivity and, when disjoined, expansion. Each source
premise maps to an earlier graph index, and every emitted step is
checked, including steps deriving source premises unused by a recipe.
The checked root must equal the original claim. `Level3.derivable`
and `restricted_verify_derivable` give baseline derivability in the
supplied context. [Source builders][pequal-book] ·
[Checked admission](../../opt-in/milawa/Silmaril/Logic/Milawa/SecondSwitch/Thms.lean)

The remaining 51 source branches are rejected by both the codec and
graph checker. Within PEQUAL, they cover substitution into negative
equality, transitivity, and the T/NIL implications, each with a disjoined
variant. The first unimplemented dispatcher entry is
`BUILD.MODUS-PONENS-LIST`, whose variadic premises require a recursive
recipe. The measured endpoint is the switch and its isolated control.

## Authorization and original records

The replay checks the original DEFINE headers and proof paths at the
following positions, with their normal Level 2 termination admission.
The exact runtime registry entries are checked again at SWITCH. The
recursive flag delegate has arity five, the supported recognizers have
arity two, and the dispatcher, proof and list delegates and wrapper
have arity four.

| Event | DEFINE |
| ---: | --- |
| 4,830 | `BUILD.REFLEXIVITY-OKP` |
| 4,851 | `BUILD.COMMUTE-PEQUAL-OKP` |
| 4,864 | `BUILD.DISJOINED-COMMUTE-PEQUAL-OKP` |
| 4,877 | `BUILD.COMMUTE-NOT-PEQUAL-OKP` |
| 4,890 | `BUILD.DISJOINED-COMMUTE-NOT-PEQUAL-OKP` |
| 5,614 | `LEVEL3.STEP-OKP` |
| 5,619 | `LEVEL3.FLAG-PROOFP-AUX` |
| 5,621 | `LEVEL3.PROOFP-AUX` |
| 5,623 | `LEVEL3.PROOF-LISTP-AUX` |
| 5,653 | `LEVEL3.PROOFP` |

The wrapper gates require its five axiom formulas, 19 theorem formulas,
and the arities `NOT/1`, `EQUAL/2`, `IFF/2` and `IF/3`. Installation
requires the exact SWITCH, Level 2 as the active checker, the definition
pins, the wrapper gates, membership of the exact fidelity formula in
the admitted theorems, and a receipt for admitting that formula under
Level 2. The receipt is made by checking the original fidelity proof with
the Level 2 graph checker. `install_authorized` proves these constraints
and preservation of the admitted theory. `fidelity_derivable` relates
the receipt to the predecessor context. This is a native installation
contract. Evaluator correspondence for the recursive source functions
in arbitrary interpretations is outside its scope. The original fidelity
statement is

```lisp
(POR* (PEQUAL* (LOGIC.APPEALP X) (QUOTE NIL))
  (POR* (PEQUAL* (LEVEL3.PROOFP X AXIOMS THMS ATBL) (QUOTE NIL))
    (PNOT* (PEQUAL* (LOGIC.PROVABLEP (LOGIC.CONCLUSION X) AXIOMS THMS ATBL)
                   (QUOTE NIL)))))
```

[Structural source pins](../../opt-in/milawa/Silmaril/Logic/Milawa/SecondSwitch/Source/Defs.lean) ·
[Pinned standalone switch implementation][standalone]

| Artifact | SHA-256 |
| --- | --- |
| First-switch file manifest | `e319c8c7d3b694265af045a53677f179e843fd412f7c32f5d641d050ae9bc499` |
| Incremental Level 3 file manifest | `d0d1cecf76aa33abcdb652abba54a6c5e92f1d581894e150430bd491a5249a33` |
| Ordered stream through 5,658 | `1a57eeae63ddbd12de28cc951d8f39112717114a2812e171b405acdb02717f29` |
| Same stream omitting only 5,657 | `61f52bbe2a9ed3dbae0d4f710651a36858a2e8fc717ad1f86ed6ee2d77a280f5` |
| Fidelity command 5,657, including LF | `18b36f1e3f9c2c146abc9e539e5259f60ea6529700ece3b72444815604118c15` |
| Fidelity proof | `cea8e5f648c499940be7ab8020e162b14f8beeddaf7e4e9ac99cb95007483dab` |
| SWITCH command 5,658, including LF | `e3d7274501c4b6b6e5a54d423f3356bcd37871717fae40d8859482c70a557dad` |
| Isolated reflexivity VERIFY | `21a2d3a4a3dafefa23142a53628d14e89e8f5684db80c7c5fc890b76487851f6` |
| Isolated reflexivity proof | `30f1a6488d3e961ce38a1b4e286fe093860bbe2c4cbe4c41220d5bbb8b531ad4` |

## Verification and reproduction

The native run checked all 1,046 records after the first switch, in
22 ranges. It reused the checked seed-to-4,612 trace cited by #6201.
The projected range inputs acquired evidential weight only by
structural comparison to checked preceding outputs. Joins compare
arities, axioms, theorems, defined bodies and rule flags. The predecessor
at 5,656 was live in the final range, with Level 2 active. From that
state the omission control was rejected, and the same reflexivity appeal
failed under Level 2 and passed after installation with a checked
baseline witness. The run took 80.93 seconds with up to eight workers,
5.46 GiB sampled aggregate peak RSS and 2,410,060 KiB maximum individual
worker RSS. [Earlier checked boundary](milawa-level2-proof-graph.md)

The source differential compares the exact dispatcher and fallback, all
24 wrapper formulas and ten DEFINE headers. It runs 68 authored cases
against the original SBCL guard and wrapper functions and Lean’s checked
recipes. Two more controls exercise unsupported methods, including an
unimplemented case accepted by the upstream dispatcher. The first-switch
tests and 233 Level 2 differential cases passed. The sequential command
staged the pinned inputs and reached event 439 at a 30-second smoke limit.
The completed ordered result uses the linked ranges.

Use a local generated tree from [the #5891 reconstruction][reference].
The wrapper verifies the manifests and original proof bytes and runs
the sequential replay from the seed. Its first-switch prefix carries
the time and memory costs in the parent guides.

```sh
milawa=/path/to/books/projects/milawa
lake --no-cache build --wfail SilmarilMilawa milawa-admission
python3 -I tools/milawa/check_level3.py "$milawa"
python3 -I tools/milawa/replay.py --reconstructed "$milawa" --second-switch
```

[reference]: https://github.com/hiloopai/silmaril-lean/blob/15c400b3647399a62023bb346926e91c0b171811/docs/projects/milawa-level3-switch.md
[parent]: https://github.com/hiloopai/silmaril-lean/pull/6201
[level3-book]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level3.lisp#L45
[pequal-book]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/pequal.lisp#L42
[standalone]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L1662
