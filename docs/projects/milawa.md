# Milawa Level 1 appeal replay

The opt-in `SilmarilMilawa` library models a first-order fragment of Jared Davis’s Milawa
checker and checks the first two VERIFY events in a publicly mirrored inline proof stream.
The Lean checker reads both original appeals, including the subappeals and substitutions.
It adds a theorem to the context only after its appeal checks and its conclusion equals
the event’s announced formula. The second appeal uses the theorem established by the first.

## Pins and licenses

Davis identifies ACL2 Community Books as the Milawa distribution. The implementation
reference is ACL2 8.7 commit `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`, with Milawa
subtree `05786ceeeedbc184ce6327a949c2787fd19148fa`. The observed commit archive is
248,590,797 bytes with SHA-256
`6e969759acc037bdcb07598179760df85a43308f074a45ef98e2dffb95385a77`.
Use the commit and subtree to identify source independently of GitHub’s generated archive.
The [replay manifest](../../tools/milawa/sources.json) pins the simplified checker source,
the public `100.events` mirror at commit `2e0928f66a86e87acf352fe77dd608de89e19017`,
and the exact first 2,622 bytes of that mirror by byte count and SHA-256. The mirror’s byte
identity with Davis’s historical download has not been established.
[Davis’s project page](https://www.kookamara.com/jared/milawa/) · [ACL2 source][tree] ·
[Archive](https://codeload.github.com/acl2/acl2/tar.gz/bc6f4f49e81a0711214a8d91f0d06e0e084d2204) ·
[Archived event format and corpus notes][archive]

| Source | License and treatment |
| --- | --- |
| ACL2 8.7 Milawa `milawa.lsp`, `milawa2.lsp` and referenced logic and level books | Kookamara LLC MIT/X11-style grant in file headers. The Lean transcription of the arities, axioms and checked rule shapes carries the [Milawa notice](../../NOTICES/Milawa). [Checker notice][license] · [Logic book notice][proofp] |
| Other ACL2 files | ACL2’s BSD-3-Clause-style root license expressly excludes a blanket grant to Community Books. Individual books may refer back to it, as `compact-print.lisp` does, or carry separate terms. [ACL2 license][acl2-license] · [Example book][compact] |
| Historical HOL4 kernel and Jitawa | The pinned HOL4 `core.lisp` has an explicit GPL-2.0-or-later notice. The standalone 2012-02-13 Jitawa zip has no license file. These artifacts are external references and have no role in this replay. [HOL4 kernel notice][gpl] · [Jitawa release page][jitawa] |
| Mirrored event bytes and historical full corpus | The mirror has no redistribution notice. The wrapper fetches and verifies the mirror in a temporary directory. The full and first-switch corpus have no verified public byte pin here. [Public mirror][mirror] · [Archived author notes][archive] |

The logic and system are described in Chapters 2–4 of Davis’s dissertation. The later
machine-code theorem concerns a separate kernel and execution model.
[Dissertation][thesis] · [Davis and Myreen’s soundness paper][paper]

## Checked fragment

- **Objects and syntax.** The object carrier has symbols, natural numbers and conses, with
  `NIL` as the list terminator and `T` a distinct symbol. The term layer supports variables,
  quoted objects and named applications with exact arities. Bare `NIL` and `T` are invalid
  as variables. The formula layer has `PEQUAL*`, `PNOT*` and `POR*`. Applied lambdas
  and untranslated surface macros are outside the profile. The restricted reader uses the existing Common Lisp lexer and dotted-list
  grammar with numeric label definition and backreference tokens. A label is available only
  after its value has been read. Undefined, self-referential and duplicate labels fail.
  Qualified names, strings, characters, floats, vectors, non-natural values and other hash
  dispatch forms are rejected. [Term syntax][terms] · [Formula syntax][formulas] ·
  [Standalone label reader][labels]
- **Appeals.** The decoder reads a method, conclusion, ordered subappeals and optional
  extras. Absent subappeals and extras have the source `NIL` meaning. Only instantiation
  accepts non-NIL extras. Its proper alist of dotted bindings uses first-match lookup and
  simultaneous substitution. Every conclusion is checked for arities. Unknown methods,
  malformed tuples and improper argument, binding or subproof lists fail.
  [Appeal layout][appeals] · [Substitution][substitution] · [Inference dispatch][dispatch]
- **Initial theory.** `prefixContext` contains the 15 initial arities, of which 12 belong
  to the source primitive whitelist. It transcribes the three initial axioms used here
  (reflexivity, equality and `T ≠ NIL`) from the source list of 56. The remaining 53
  formulas, including the four initial defining equations, are outside this context.
  `prefixContext_valid` proves the three formulas true in the object semantics for
  every interpretation of the named functions. Before replay, Lean reads the literal
  arity lists and first three axioms from the pinned source and checks exact equality
  with these entries. [Primitive table][primitives] ·
  [Initial arities and selected axioms][initial] · [Complete source list][axioms]
- **Soundness.** `Formula.Valid` means satisfaction under every valuation. Its definition
  evaluates terms with a supplied function interpretation and gives the three formula
  constructors their ordinary logical meanings. `Appeal.check_sound` proves tree checking
  preserves this validity in every interpretation that satisfies the context. If the
  context explicitly enables base evaluation, soundness also requires
  `Interpretation.BaseCompatible`, described below.
  `VerifyEvent.apply_sound` proves both validity of the announced formula and preservation of
  context validity. Neither statement depends on the wire parser or the host wrapper.
  The Lean checker is a supported-fragment implementation. No equivalence with either
  Lisp checker is claimed.

| Base method | Coverage |
| --- | --- |
| axiom, theorem | Exact formula membership and no premises or extras |
| propositional-schema | `¬A ∨ A` with no premises or extras |
| expansion | `B` gives `A ∨ B` |
| contraction | `A ∨ A` gives `A` |
| associativity | `A ∨ (B ∨ C)` gives `(A ∨ B) ∨ C` |
| cut | Ordered `A ∨ B`, `¬A ∨ C` give `B ∨ C` |
| instantiation | One premise and an optional substitution. The conclusion must be its exact simultaneous instance. |
| functional-equality | An ordered right spine of negated equalities followed by equality of two applications of the same function. The ordered left and right hypothesis terms must exactly match the two argument lists. Zero arguments need no hypotheses. No subappeals or extras. [Source rule][functional-equality] |
| base-eval | Explicit context opt-in. A whitelisted application to immediate quoted objects must have the primitive and active world arity and equal the computed quoted result. No subappeals or extras. [Source rule][base-eval] |
| beta-reduction, induction | Rejected and outside the soundness implementation |
| skip | Rejected. This is an ACL2 host-model method and is omitted by the standalone export. |
| Other methods | Rejected, including later-level methods and wrapper appeals |

The first appeal has 21 distinct subgraph nodes and uses seven supported methods. The second
has 32 and adds theorem lookup. These are counts by shared cons identity in the reference
reader, including the root. The checker covers ten of the 12 standalone dispatch cases,
with base evaluation enabled explicitly. Both original appeals use the unchanged replay context.
The inline reader accepts VERIFY only. DEFINE (including measure proofs), SKOLEM, SWITCH,
FINISH, historical PRINT and EVAL, and unknown events are rejected if encountered in the
requested prefix. The remainder of the pinned 100-event list is outside the replay.
[First proof builder][first] · [Second proof builder][second] · [Standalone event dispatch][events]

### Primitive evaluation and trust

The evaluator uses the source whitelist of twelve names, independent of extensions to the
active arity table. The table and evaluator share one specification. Arithmetic completes
non-naturals to zero and subtracts with saturation. Selectors return `NIL` on atoms. Only
`NIL` is false in `IF`. Symbol comparison fixes non-symbols to `NIL` and compares names
lexicographically by character code, the order exercised by the SBCL reference runs.
`baseValue_isSome_iff` proves the exact domain in terms of whitelist membership and the
primitive arity of the immediate quoted arguments. The appeal checker separately checks the
active arity table. [Whitelist and evaluator][base-eval] · [Standalone primitive definitions][primitive-objects]

`Interpretation.BaseCompatible` requires equality of the primitive function assignments
with their specified object operations for every argument tuple at the declared arity.
`baseValue_sound` proves that this condition transfers a computed value to the independent
term evaluation semantics. `baseInterpretation_compatible` supplies a model with arbitrary
fallback operations. Functional equality only uses congruence of function application and
does not need primitive compatibility. The default `prefixContext` leaves base evaluation
disabled and retains the same arities and three axioms. [Functional equality source][functional-equality]

The oracle is the original standalone Common Lisp checker. It uses unbounded natural addition
on the Milawa object universe. The simplified `milawa2.lsp` host wrapper errors on sums at
or above `2^30`, so the comparison makes no claim about that runtime’s overflow behavior or
other hosts’ symbol orders. It uses no executable ACL2 state or host attachments.
[Original arithmetic][primitive-objects] · [Simplified overflow guard][simplified-overflow]

Beta reduction still needs applied-lambda syntax with distinct variable formals, a body closed
over those formals, matching arity and a substitution/evaluation theorem for local binding.
Induction still needs the source basis, case, ordinal and decrease obligations, with a
well-founded semantics for the ordinal interpretation. The named rules are rejected at
decoding. [Applied lambda guards][terms] · [Beta rule][beta-rule] · [Induction rule][induction-rule]

## Bootstrap coverage

The following is a source inventory. No checker replacement is performed here.
In host generation the tactic certificates precede `tactics-acl2` and `interface-acl2`.
The latter uses the ACL2 Level 11 certificate. The host then generates the ordered
utilities, logic, Level 2 through Level 11, and user streams. Independent standalone
replay starts with `logic.proofp` and an empty theorem table. It consumes utilities
and logic under that checker and checks the following transitions. The previous checker
must accept the successor’s fidelity formula before SWITCH can select the successor.
The user stream stays at Level 11. The alternative inline exporter inlines proof files,
preserves SWITCH and strips FINISH. [Generation graph][make] · [Standalone replay graph][final] ·
[Installation protocol][install] · [Inline export][export]

| Transition | New dispatcher clauses | Main addition | Bootstrap source |
| --- | ---: | --- | --- |
| 1 → 2 | 25 | Propositional builders | [level2][l2] |
| 2 → 3 | 56 | Equality, IFF and literal builders | [level3][l3] |
| 3 → 4 | 34 | Clause splitting, calculation and trace helpers | [level4][l4] |
| 4 → 5 | 25 | Equality traces, clause update and applied lambda helpers | [level5][l5] |
| 5 → 6 | 3 | Simple splitting and factoring | [level6][l6] |
| 6 → 7 | 1 | General clause splitting | [level7][l7] |
| 7 → 8 | 2 | Rewrite traces and a definition-context wrapper | [level8][l8] |
| 8 → 9 | 1 | World-indexed unconditional rewriting | [level9][l9] |
| 9 → 10 | 1 | Conditional rewrite plans | [level10][l10] |
| 10 → 11 | 1 | World-aware tactic skeleton compiler | [level11][l11] |

Counts exclude predecessor fallback and commented cases. The ACL2 host can skip proof
compilation under `%building nil`. Its model also exposes raw Lisp attachments and has
admitted ACL2 lemmas in the Level 11 partition book, with corresponding Milawa
`%autoprove` calls. An ACL2 book certificate and the independently checked Milawa proof
stream are different forms of evidence. The host build, remaining logical stages,
automation, original per-file proof reader and the full independent replay remain unverified
by this library. Silmaril’s ACL2 starting point is the landed [#5521 commit][acl2-base].
Its ACL2 book development and [#5442][pr5442] check translated definitions and supply
Lean derivations. An interpretation between their
ACL2 fragment and Milawa would require a shared object domain, name and arity mapping,
and a proof of satisfaction preservation. [Host build switch][building] · [Admitted host lemmas][host]

## Reproduce

From the repository root, use the pinned `lean-toolchain` and run:

```sh
lake build --wfail SilmarilMilawa
lake query SilmarilMilawa:modules
lake env lean -DautoImplicit=false -DwarningAsError=true tests/milawa/Checks.lean
bash scripts/check-layout.sh
python3 -I tools/milawa/replay.py
```

The test file checks malformed wire data and rejected proof structures, and runs
`#print axioms` on the public soundness, compatibility and guard theorems. The Python wrapper checks
both input pins before invoking Lean and passes the verified source and event bytes directly.
Replay executes the proved checker using Lean’s evaluator. A successful run reports both
theorem names as accepted.

Use `--kernel PATH --events PATH` for local copies of the full pinned inputs. To supply only
the initial appeals, take the first 2,622 bytes of the pinned mirror, including the opening
list delimiter. Lean reads two complete events from that prefix.

```sh
head -c 2622 100.events > initial-prefix.events
python3 -I tools/milawa/replay.py --kernel milawa2.lsp --prefix initial-prefix.events
```

The wrapper verifies the local prefix against its own byte count and digest. The direct
Lean driver is available for inspecting inputs outside the wrapper’s provenance check.

For the independent primitive comparison, use SBCL and a temporary directory. The shared
authored fixtures exercise both verdicts for each added rule, all twelve primitives,
the two arity guards and a sum above the simplified runtime’s bound. The reference driver
loads the pinned standalone source up to its image-save event and calls its appeal recognizer
and proof checker. Both runners check the independently specified verdicts.

```sh
(
  set -eu
  milawa_tmp=$(mktemp -d)
  milawa_source="$milawa_tmp/milawa.lsp"
  curl -fLsS -o "$milawa_source" \
    https://raw.githubusercontent.com/acl2/acl2/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp
  printf '%s  %s\n' 7d02cc564b294aa6239567f2f368e52ce54fbbce2e81f4458c56a86da1b7c2ce "$milawa_source" |
    sha256sum -c -
  sbcl --script tests/milawa/primitives-reference.lisp "$milawa_source" \
    tests/milawa/level1-primitives.sexp > "$milawa_tmp/reference"
  lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/milawa/Primitives.lean \
    tests/milawa/level1-primitives.sexp > "$milawa_tmp/lean"
  diff -u "$milawa_tmp/reference" "$milawa_tmp/lean"
)
```

The four library modules live under `opt-in/milawa/Silmaril` with the usual module names:
`Silmaril.Logic.Milawa.Defs`, `Silmaril.Logic.Milawa.Thms`,
`Silmaril.Proofs.Logic.Milawa.Soundness` and `Silmaril.ProofFormats.Milawa.Defs`.
The separate Lake library is absent from `defaultTargets` and the default library’s source
directory globs. The runtime reader imports the core definitions and Common Lisp reader.
The soundness proofs are imported through the theorem header.

[tree]: https://github.com/acl2/acl2/tree/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa
[archive]: https://web.archive.org/web/20160424193800id_/http://www.cs.utexas.edu:80/~jared/milawa/jitawa-core/readme.html
[mirror]: https://github.com/melvinzhang/milawa-on-jitawa/blob/2e0928f66a86e87acf352fe77dd608de89e19017/100.events
[license]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L1-L31
[proofp]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/proofp.lisp#L1-L31
[acl2-license]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/LICENSE#L1-L29
[compact]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/interface/compact-print.lisp#L1-L7
[gpl]: https://github.com/HOL-Theorem-Prover/HOL/blob/652d1f0aad5cd537ed1e5d470ba3444e70ba470e/examples/theorem-prover/milawa-prover/core.lisp#L16-L31
[jitawa]: https://www.cl.cam.ac.uk/~mom22/jitawa/
[thesis]: https://www.kookamara.com/jared/milawa/Documentation/dissertation.pdf
[paper]: https://www.cl.cam.ac.uk/~mom22/2015-jar-milawa.pdf
[terms]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/terms.lisp#L325-L410
[formulas]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/formulas.lisp#L43-L61
[labels]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L1878-L1902
[appeals]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/proofp.lisp#L42-L150
[substitution]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/substitute-term.lisp#L155-L195
[dispatch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/proofp.lisp#L1150-L1191
[primitives]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L782-L795
[initial]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L1339-L1357
[axioms]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L1345-L1609
[first]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/pequal.lisp#L112-L129
[second]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/pequal.lisp#L264-L275
[events]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L1813-L1846
[make]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/Makefile#L120-L249
[final]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/final-checks.sh#L49-L110
[install]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/interface/core.lisp#L1460-L1548
[export]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/jitawa/export.lisp#L52-L108
[l2]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level2/level2.lisp#L103-L106
[l3]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level3/level3.lisp#L132-L135
[l4]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level4/level4.lisp#L140-L143
[l5]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level5/level5.lisp#L139-L142
[l6]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level6/level6.lisp#L140-L143
[l7]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level7/level7.lisp#L140-L143
[l8]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level8/level8.lisp#L156-L164
[l9]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level9/level9.lisp#L198-L205
[l10]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level10/level10.lisp#L197-L204
[l11]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level11/level11.lisp#L210-L217
[building]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/interface/core.lisp#L647-L734
[host]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level11/partition.lisp#L67-L145
[pr5442]: https://github.com/hiloopai/silmaril-lean/pull/5442
[acl2-base]: https://github.com/hiloopai/silmaril-lean/commit/ca95b3d58a39cdd8b0df9d74ccbdd1df9337080b
[functional-equality]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L694-L717
[base-eval]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L815-L882
[primitive-objects]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L141-L171
[simplified-overflow]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L93-L101
[beta-rule]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/proofp.lisp#L787-L808
[induction-rule]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/proofp.lisp#L885-L956
