# Milawa’s native Level 2 dispatcher in Lean

The opt-in dispatcher implements all 26 additional method guards in the pinned
ACL2 8.7 `LEVEL2.STEP-OKP`. It recursively checks ordered subappeals and uses the
existing Lean Level 1 checker for the fallback. A separate path expands the
additional rules into Level 1 appeals and checks the exact resulting conclusion
and proof. The dispatcher can be built independently of the historical world
reconstruction. [Pinned dispatcher][dispatcher] · [Frozen checker protocol](milawa-staged-checker.md)

## Guards, proof production, and scope

All 26 guards come from the same `defderiv` recognizer generator. A rule checks
its exact method tag, NIL extras, the exact ordered subproof count, the
conclusion and each subproof’s conclusion against the source patterns, and the
arities of new `:from` formula arguments. Repeated pattern variables must match
the same formula structurally. The three expansion methods check their new
formula argument against the supplied arity table. Arity checks on a proof
argument are handled by recursive proof checking. The opt-in codec enforces the
supported appeal syntax and rejects unknown methods. [Recognizer generator][generator] · [Generated guard][guard]
· [Pattern compiler][patterns]

- `Level2.checkRule` checks an individual step. `Level2.check` also checks all
  subappeals. The fallback calls the same `checkStep` used by the fixed Lean
  Level 1 checker, with its context and profile flags. This stack inherits
  eleven of the twelve standalone base cases. Induction is in a separate
  development. [Standalone dispatcher][base] · [Induction PR][induction]
- `Level2.expand` interprets the source derivations as recipes for appeals
  formed from propositional schema, expansion, contraction, associativity,
  and cut. It uses the original input proofs and source references
  between lines. Eighteen helper builders contribute recipes without acquiring
  dispatcher tags. For example, the right-expansion recipe uses the actual
  `@given x` conclusion from `:from`. The printed first-line annotation in
  the source has the expanded formula. [Source example][right-expansion]
  · [Lean rule declarations](../../opt-in/milawa/Silmaril/Logic/Milawa/Level2/Rules/Defs.lean)
- `Level2.witness` requires direct acceptance and returns an expansion only
  after checking it with the fixed Level 1 checker and comparing its
  conclusion structurally. `witness_spec` proves those three properties.
  `checked_derivable` proves baseline derivability for every appeal accepted
  by that witness path, with the witness and its check as evidence.
  `witness_of_baseline` proves that each valid Level 1 appeal passes the
  witness path unchanged. The differential suite checks agreement between
  direct acceptance and witness production on the cases below. General
  completeness of witness production for direct Level 2 acceptance remains
  open. [Lean theorems](../../opt-in/milawa/Silmaril/Logic/Milawa/Level2/Thms.lean)

`Wire.level2Syntax` is available for a caller-selected frozen profile. The
existing Level 1 reader, frozen switch fixture and two-event replay retain
their profiles. The follow-up leaves source admission, induction integration,
evaluator linkage to the historically admitted `LEVEL2.PROOFP` body, and the
4,612-event switch replay to the history development. [Historical first-switch contract][reference]

## Rule sources

The order below is the pinned dispatcher order. The referenced builders give
both the guard patterns and the proof derivations used for expansion.

| Rule | ACL2 8.7 source |
| --- | --- |
| `BUILD.COMMUTE-OR` | [build/prop.lisp:42–47][commute] |
| `BUILD.RIGHT-EXPANSION` | [build/prop.lisp:49–55][right-expansion] |
| `BUILD.MODUS-PONENS` | [build/prop.lisp:57–65][mp] |
| `BUILD.MODUS-PONENS-2` | [build/prop.lisp:67–75][mp2] |
| `BUILD.RIGHT-ASSOCIATIVITY` | [build/prop.lisp:77–85][rassoc] |
| `BUILD.DISJOINED-LEFT-EXPANSION` | [build/prop.lisp:87–95][dlexp] |
| `BUILD.DISJOINED-RIGHT-EXPANSION` | [build/prop.lisp:97–106][drexp] |
| `BUILD.DISJOINED-CONTRACTION` | [build/prop.lisp:108–116][dcontr] |
| `BUILD.CANCEL-NEG-NEG` | [build/prop.lisp:118–123][cancel] |
| `BUILD.INSERT-NEG-NEG` | [build/prop.lisp:125–131][insert] |
| `BUILD.LHS-INSERT-NEG-NEG` | [build/prop.lisp:133–140][lhsinsert] |
| `BUILD.MERGE-NEGATIVES` | [build/prop.lisp:149–160][merge-neg] |
| `BUILD.MERGE-IMPLICATIONS` | [build/prop.lisp:187–195][merge-imp] |
| `BUILD.DISJOINED-COMMUTE-OR` | [build/prop.lisp:209–219][dcommute] |
| `BUILD.DISJOINED-RIGHT-ASSOCIATIVITY` | [build/prop.lisp:292–300][drassoc] |
| `BUILD.DISJOINED-ASSOCIATIVITY` | [build/prop.lisp:310–317][dassoc] |
| `BUILD.DISJOINED-CUT` | [build/prop.lisp:341–349][dcut] |
| `BUILD.DISJOINED-MODUS-PONENS` | [build/prop.lisp:351–366][dmp] |
| `BUILD.DISJOINED-MODUS-PONENS-2` | [build/prop.lisp:368–383][dmp2] |
| `BUILD.LHS-COMMUTE-OR-THEN-RASSOC` | [clauses/prop.lisp:40–48][lhs-commute] |
| `RW.CREWRITE-TWIDDLE-BLDR` | [rewrite/prop.lisp:40–48][rw-twiddle] |
| `RW.CREWRITE-TWIDDLE2-BLDR` | [rewrite/prop.lisp:62–70][rw-twiddle2] |
| `CLAUSE.AUX-SPLIT-TWIDDLE` | [clauses/prop.lisp:86–94][split-twiddle] |
| `CLAUSE.AUX-SPLIT-TWIDDLE2` | [clauses/prop.lisp:151–159][split-twiddle2] |
| `CLAUSE.AUX-SPLIT-DEFAULT-3-BLDR` | [clauses/prop.lisp:62–70][split-default] |
| `CLAUSE.AUX-LIMSPLIT-CUTOFF-STEP-BLDR` | [clauses/prop.lisp:50–60][limsplit] |

## Reproduce

Run with the repository Lean toolchain, Python 3, and SBCL. The script
hash-checks seven pinned source files and stages them in a temporary directory.

```sh
lake build --wfail SilmarilMilawa
python3 -I tools/milawa/check_level2.py
lake env lean -DautoImplicit=false -DwarningAsError=true tests/milawa/Checks.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/milawa/Staged.lean
python3 -I tools/milawa/replay.py
bash scripts/check-layout.sh
lake query SilmarilMilawa:modules
lake query Silmaril:modules
```

Supply `--milawa-dir /path/to/books/projects/milawa` to use a verified local copy
of the same source. The SBCL test host uses the pinned generator and context
compiler to construct each recognizer, then runs the pinned recursive dispatch
with the standalone Level 1 primitives. The host supplies empty ACL2
builder metadata for these propositional definitions and omits ACL2 declaration
forms from the compiled functions. This checks source verdicts on fixture
inputs. Lean’s proof acceptance relies on its own baseline checker.

The suite compares exact names and order, step verdicts and whole-appeal
verdicts. The 233 cases include positive appeals for each rule, explicit NIL
extras, mutated conclusions and child conclusions, extra or missing premises,
reordered binary premises, failed child proof checks, supplied-formula arity
mutations, a nested mixed appeal, unknown method rejection and Level 1
fallback. The Lean path returns 58 checked witnesses. The test prints axiom
dependencies of the witness theorems and codec. The default library and tool
targets carry no dependency on the Level 2 modules.
[Differential runner and source pins](../../tools/milawa/check_level2.py)

[dispatcher]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level2.lisp#L43-L130
[generator]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/defderiv.lisp#L324-L337
[patterns]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/context.lisp#L683-L787
[base]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp#L948-L987
[induction]: https://github.com/hiloopai/silmaril-lean/pull/5777
[reference]: https://github.com/hiloopai/silmaril-lean/blob/3c32f035337e055ba24a0327b8a4f9ee8a9e6644/docs/projects/milawa-first-switch.md
[guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/defderiv.lisp#L437-L451
[commute]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L42-L47
[right-expansion]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L49-L55
[mp]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L57-L65
[mp2]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L67-L75
[rassoc]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L77-L85
[dlexp]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L87-L95
[drexp]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L97-L106
[dcontr]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L108-L116
[cancel]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L118-L123
[insert]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L125-L131
[lhsinsert]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L133-L140
[merge-neg]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L149-L160
[merge-imp]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L187-L195
[dcommute]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L209-L219
[drassoc]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L292-L300
[dassoc]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L310-L317
[dcut]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L341-L349
[dmp]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L351-L366
[dmp2]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L368-L383
[lhs-commute]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/prop.lisp#L40-L48
[rw-twiddle]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/prop.lisp#L40-L48
[rw-twiddle2]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/prop.lisp#L62-L70
[split-twiddle]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/prop.lisp#L86-L94
[split-twiddle2]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/prop.lisp#L151-L159
[split-default]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/prop.lisp#L62-L70
[limsplit]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/prop.lisp#L50-L60
