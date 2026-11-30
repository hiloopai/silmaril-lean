# Fidelity-authorized restricted Level 4 switch in Lean

The opt-in replay consumes the original fidelity VERIFY at 6,822 under
Level 3 and the original `(SWITCH LEVEL4.PROOFP)` at 6,823. The installed
native successor implements 30 of the 34 Level 4 dispatcher entries.
It uses the same checked Level 3 fallback. The input is the repaired
stream from [#6137 at `f883fd8e`][reference], beginning with the
structurally linked history checked in [#6223 at `a838e5d1`][predecessor].

## Dispatcher and graph witnesses

The exact dispatcher contains 34 branches in source order before
`(T (LEVEL3.STEP-OKP X AXIOMS THMS ATBL))`. The cutoff and clause
compiler branches call their guards with `X`. Both rewrite trace
branches pass `X THMS ATBL`. The other 30 pass `X ATBL`.
The source proof-list and proof delegates call the shared recursive
flag with different tags. [Source dispatcher][dispatcher] ·
[Generated inventory](../../opt-in/milawa/Silmaril/Logic/Milawa/Level4/Generated/Defs.lean)

Twenty-five exposed rules use the fixed-shape compiler from #6223.
The generated data includes one internal helper, which cannot appear
as its own proof method. Source argument shapes, repeated metavariables,
ordered premises and explicit supplied-term checks are retained.
`EVAL-LEMMA-1-BLDR` checks that the quoted condition is non-NIL.
The compiler resolves the two bare `c` annotations in
`CLAUSE.FACTOR-BLDR-LEMMA-1` to the fixed else term bound by `:from`.
The emitted step still has to pass the proof checker.
[Generator](../../tools/milawa/generate_level4.py) · [Factor derivation][factor]

The five hand-written rules are the negative and double-negative
standardizers, the obvious-term builder and the two equal-by-arguments
builders. The standardizers match the six negative forms involving
`NOT`, `IF`, `EQUAL` and `IFF`, including NIL on either side of binary
forms and the source's left-NIL precedence. They emit checked
reflexivity, instantiation, congruence and transitivity steps. The
argument rules require the exact ordered equalities of one function's
arguments, including any common left disjunct. Their recipes use
baseline functional equality and checked premise conversions.
[Source of the standardizers][negative] ·
[Native graph architecture](../../opt-in/milawa/Silmaril/Logic/Milawa/Level4/Defs.lean)

The following four methods fail closed in both the decoder and graph
checker.

| Unsupported method | Remaining proof work |
| --- | --- |
| `CLAUSE.LIMSPLIT-CUTOFF-BLDR-NICE` | Decode ordered term-list extras and prove the exact clause rearrangement. |
| `RW.COMPILE-CREWRITE-RULE-TRACE-LEMMA1` | Decode and validate the context-sensitive rule and substitution, then derive the instantiated rule result from its ordered hypotheses. |
| `RW.COMPILE-CREWRITE-RULE-TRACE-LEMMA2` | Carry the same rule and substitution checks through a shared disjunct. |
| `CLAUSE.PROVE-ARBITRARY-FORMULA-FROM-ITS-CLAUSE` | Implement the recursive formula-to-clause construction and a checked inverse derivation. |

Lowering preserves the ordered child indices and checks the exact root
claims through Level 3's baseline-witness graph. The proof of
`graph_derivable` applies to the result of checking the emitted graph.
The installation theorem requires the pinned registry, exact SWITCH,
wrapper hypotheses and a checked Level 3 admission of the fidelity
theorem, along with its exact formula in the admitted theorem list.
Its result preserves the admitted theory. This is a native installation
contract relative to that theory. General evaluator correspondence for
`LEVEL4.PROOFP` is outside its scope.
[Lean theorems](../../opt-in/milawa/Silmaril/Logic/Milawa/ThirdSwitch/Thms.lean)

## Source authorization

The replay wrapper authenticates 45 original DEFINE records by index
and SHA-256 before passing their decoded objects to Lean. Lean checks
the actual admitted definitions and arities against those exact objects.
The pins cover all 34 recognizers, the five dispatcher and wrapper
definitions, and six helper definitions. The dispatcher, flag and
wrapper bodies are also constructed independently and compared
structurally. Their original DEFINEs occur at 6,779, 6,784 and 6,818.
The proof and list delegates occur at 6,786 and 6,788.
The six helper pins include the repeated `DEFINITION-OF-NOT` record
at the explicitly repaired path. The wrapper checks six axiom formulas,
29 theorem formulas and the arities of NOT, EQUAL, IFF and IF.
[Exact DEFINE manifest](../../tools/milawa/level4-definitions.tsv) ·
[Structural checks](../../opt-in/milawa/Silmaril/Logic/Milawa/ThirdSwitch/Source/Defs.lean)

| Artifact | SHA-256 |
| --- | --- |
| Literal stream through 6,823 | `1f4d4a03f1bb323d2a29c511d739ecf14f3c0e638f1771b2a35b74c8f83372e5` |
| Repaired stream through 6,823 | `32b28e2a129dccc56d27044e0eae7979203f5b6e8baeb5025c105e1f1de85b35` |
| Repaired stream omitting only 6,822 | `34d6b2590b48834c0cb00435dc1cda3d562f57027eb7edcd506f85378c29f88c` |
| Fidelity command at 6,822, including LF | `f9fc9856612d34b0650ba8777f718ed3f39b50fe32e2e56205340e2897b97960` |
| Fidelity proof | `8fd467bfceb6b2ec340f162b4bb34868568228616b6670e2e450b2a6c1cf8eaa` |
| SWITCH at 6,823, including LF | `d014e5f5c40bad29f0e40adeed6f36b248c8abd173d1b12a9242a2282650572d` |
| Shared control VERIFY | `12124008d3a432f35658cc542310685d6738e22523e723f5ac959918ede2d241` |
| Shared control appeal | `22eac32f26dfc682f5c7fe0f3cc5a7ef638d8e11af967ef820ea6cd9d722d593` |

The literal stream still fails at missing proof bytes at 5,722. The
repaired stream names the two reconstructed paths at 5,722 and 5,723
explicitly. Both repaired records were checked in #6223. This replay
uses the same repairs and omits no predecessor records.

## Verification and reproduction

The native tail reprojected the exact repaired history and linked it
to all prior successful ranges through 6,821. It rechecked the fidelity
proof, confirmed that the switch failed from the 6,821 state without
that proof, then tested the same decoded appeal against Level 3 and
restricted Level 4 with the same admitted theory. Level 3 rejected
the appeal. Level 4 proved the exact conclusion
`(PEQUAL* (NOT X) (NOT X))` using an axiom and instantiation in the
checked baseline graph. The installed context matched the checked
predecessor plus fidelity structurally.

The native tail took 1.47 seconds and 94,860 KiB peak RSS under a
40-second wall bound. The already checked history through 6,821
was reused. The check performs no post-switch corpus replay.

The warnings-strict build and 252 Level 4 source differential cases
passed, including all 30 supported methods and mutations of premises,
conclusions, extras, arities and wrapper gates. The cutoff control
passes upstream and is rejected in this slice. All four unsupported
methods were tested through the codec and graph independently.
The earlier Level 2 and Level 3 differentials and Milawa regressions
passed. The sequential CLI was smoke-tested through event 428 at a
30-second bound. The linked tail supplies the measured switch result.

Use a generated tree and the local `audit` output from #6137. The
sequential command checks the full history from the seed.

```sh
milawa=/path/to/books/projects/milawa
audit=/path/to/level4-audit
lake --no-cache build --wfail SilmarilMilawa milawa-admission
python3 -I tools/milawa/check_level4.py "$milawa" "$audit"
python3 -I tools/milawa/replay.py --reconstructed "$milawa" \
  --level4-audit "$audit" --third-switch
```

Regenerate the fixed-shape catalog from the same tree.

```sh
catalog=$(mktemp)
python3 -I tools/milawa/generate_level4.py "$milawa" "$catalog"
cmp "$catalog" opt-in/milawa/Silmaril/Logic/Milawa/Level4/Generated/Defs.lean
```

[reference]: https://github.com/hiloopai/silmaril-lean/blob/f883fd8e16b011524e6e91ab3aee3a1c7a7d15f6/docs/projects/milawa-level4-switch.md
[predecessor]: https://github.com/hiloopai/silmaril-lean/pull/6223
[dispatcher]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level4.lisp#L46
[factor]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/if-lifting/factor-bldr.lisp#L92
[negative]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/basic-bldrs.lisp#L145
