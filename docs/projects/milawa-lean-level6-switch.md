# Restricted native Level 6 switch

The linked Lean check accepted exact SWITCH **8,557** after rechecking
fidelity **8,556** under Level 5. The unchanged simple-split appeal
failed under Level 5 and passed under the restricted Level 6 successor.
The run uses the audited [#6402 source reconstruction][reference] and
the checked [#6447 predecessor][predecessor].

## Source and native scope

| Dispatcher order | Method | Source predicate and arguments | Lean coverage |
| --- | --- | --- | --- |
| 1 | `CLAUSE.SIMPLE-SPLIT-BLDR` | `CLAUSE.SIMPLE-SPLIT-BLDR-OKP X ATBL` | Ordinary and negative defaults |
| 2 | `CLAUSE.SIMPLE-LIMSPLIT-BLDR` | `CLAUSE.SIMPLE-LIMSPLIT-BLDR-OKP X ATBL` | Rejected |
| 3 | `CLAUSE.FACTOR-BLDR` | `CLAUSE.FACTOR-BLDR-OKP X ATBL` | Rejected |
| Default | `LEVEL5.STEP-OKP` | `X AXIOMS THMS ATBL` | Inherited checked graph with the Level 4 cutoff still fail-closed |

The pinned [source dispatcher][dispatch] runs the three predicates in
that order before the Level 5 fallback. The limited splitter expects
a proper nonempty clause and a natural limit, with the exact ordered
outputs as child conclusions. Factor expects a term and a nonempty
assignment map with well-formed domain terms. It takes no child proofs.
These two predicates have source-positive rejection fixtures.

The native simple-split guard checks the nonempty term spine, arities,
the conclusion of the unsplit clause, and the exact ordered list of
premise conclusions. The source consumes the cons spine of its extras
and ignores the final atom. In the supported arms, the splitter
normalizes negative encodings to `NOT` and accumulates one frontier
clause in reverse order. The recipe uses checked propositional subset, then checked
term equalities and clause substitution to recover the original
conclusion. An already matching premise can be reused directly.
Conditional branches and double-negation elimination remain outside
this slice. All emitted nodes pass through the prior graph checkers.
[Source simple-split guard][split] · [Lean recipe](../../opt-in/milawa/Silmaril/Logic/Milawa/Level6/Defs.lean)

## Installation and pins

The stager pins ten ordered [DEFINE records](../../tools/milawa/level6-definitions.tsv)
with manifest SHA-256
`86743e944694c290cd2475c6a29247589dbec69f75c3f691740c9adc2c6e12d4`.
They cover the three recognizers, five checker entry points and the
two splitter functions. Lean compares those definitions with the
admitted bodies and arities and independently rebuilds the dispatcher,
wrapper, flag recursion, delegates, simple-split recognizer and its
entry function. It compares the admitted fallback with the already
checked Level 5 dispatcher. The wrapper checks six axioms and 41
theorems, including the extra `THEOREM-NOT-OF-NOT-UNDER-IFF` formula
admitted at 48, and the exact `NOT/1`, `EQUAL/2`, `IFF/2`, `IF/3`
arities. The typed table supplies the source `MAPP` property.

| Event | Command SHA-256 with LF | Proof SHA-256 |
| --- | --- | --- |
| 8,556 VERIFY | `47a6e63cb2840e94413013ee69ce8c6ef34a0b705aefb9a681e77edf417cb9d9` | `2c5e7529e33dfcce4a6dfb7e48bacd92cfc0f3e3874422734b9ba3df21bb2fcf` |
| 8,557 SWITCH | `c5b21288450b2f386ca397c9d5eaf28cfe25695c7df204a9228fbfc3c8f09229` | — |
| 8,558 isolated appeal | `364f93b1e69e0f5a1cf2febfc089135b565f06de079b56413b39cf81a6b142af` | `bba9c1d613838cf61500774e91d01b6bbda42ff746003a6805b934c4697cd286` |

The exact fidelity formula is `Staged.fidelity "LEVEL6.PROOFP"`.
Installation requires both the checked Level 5 admission receipt and
the formula in the theorem list. The omission test uses the same
pre-fidelity history with the original SWITCH. The same-appeal test
uses the exact bytes before and after installation in the post-fidelity
context. The old reader refuses its native method, and the inherited
graph dispatch also refuses that tag. The control admission is
ephemeral. [Authorization and derivability theorems](../../opt-in/milawa/Silmaril/Logic/Milawa/FifthSwitch/Thms.lean)

The Lean contract covers checked baseline witnesses in the inherited
contextual model, including its conditions for primitive evaluation
and induction. It authorizes a mechanically restricted successor.
General evaluator correspondence to the full upstream Level 6 checker
is outside this scope.

## Verification and reproduction

The bounded run linked at checked event 8,545, rechecked all ten
records through 8,555 under Level 5 and compared the full ordered
boundary state. It then checked 8,556–8,557 and both controls. The
run took 13.89 s at 647,748 KiB peak RSS. The switch tail and controls
took 68 ms. The identical successor appeal has two source nodes and
lowers to a checked nine-node Level 1 witness.

The warnings-strict build passed. The differential checks passed
35 cases and five source-positive exclusions. Mutations cover
clause order, arity, context, proof shape, the switch, fidelity
header and path, and changes to each pinned body. The Level 5
regression passed 282 cases and the inherited cutoff control. The
four authorization and derivability theorems use only
`propext`, `Classical.choice` and `Quot.sound`. The public sequential
smoke reached event 446 in 35 s. The bounded repository-wide check
reached dependency and library compilation.

Set `milawa` to the ACL2 8.7 checkout at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` and `audit4`, `audit5`,
and `audit6` to the local audited outputs. The public sequential
command starts at the seed.

```sh
lake --no-cache build --wfail SilmarilMilawa milawa-admission
python3 -I tools/milawa/check_level6.py "$milawa" "$audit6"
python3 -I tools/milawa/replay.py --reconstructed "$milawa" \
  --level4-audit "$audit4" --level5-audit "$audit5" --level6-audit "$audit6" \
  --fifth-switch
```

The linked Lean verdict is independent of the [standalone receipt][standalone].
The standalone fresh-seed run accepted through event 8,558. Its
separate checkpoint failed while saving the image after 8,099, so
its negative controls are still unrun. The positive streams retain
the two documented repairs at 5,722–5,723. The literal stream's
missing path at 5,722 is a separate result.

[reference]: https://github.com/hiloopai/silmaril-lean/blob/4094f3f1e83b742565f24513033d95121b9467f4/docs/projects/milawa-level6-switch.md
[predecessor]: https://github.com/hiloopai/silmaril-lean/blob/26b53324cb5b3c81b03bd157d032e42962cd94ac/docs/projects/milawa-lean-level6-scaling.md
[standalone]: https://github.com/hiloopai/silmaril-lean/pull/6402#issuecomment-7289044913
[dispatch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level6.lisp#L42
[split]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-split-bldr.lisp#L296
