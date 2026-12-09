# Milawa Level 8 EqTrace

The EqTrace slice uses the landed Level 1 `Term`, `Formula`, `Context`,
`Appeal` and `Derives` API. Its source is ACL2 8.7 at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`. [Level 1 API][level1] ·
[EqTrace dispatch][dispatch] · [EqTrace compiler][compiler]

## Interfaces for Level 8

Import `Silmaril.Logic.Milawa.Level8.EqTrace.Thms`. Supply a decoded
`EqTrace.Tree` and the same ordered Level 8 `Hypbox` to each call.
`sourceGuard` validates the box arities, node endpoint arities and order,
method-specific fields and recursively ordered children. `selectHypothesis`
gives the first matching position on the left, then the first on the right.
`ordered_hypothesis_spec` ties the choice back to the original box and exact
endpoints. The selected position preserves duplicates, surrounding terms and
the left/right grouping. [Hypbox formula][hypbox] · [EqTrace formula][formula]

| Use | Entry points and exact result |
| --- | --- |
| Validate a node | `stepGuard box method ends childEndpoints` handles the ordered local fields. `sourceGuard ctx box tree` also checks every child and the arities. |
| Compile a relation | `prepare` returns a `Recipe (tree.ends.formula box)`. When the recipe inputs hold, `lower` returns its same-context Level 1 appeal. The target is `hypboxFormula ∨ ((IFF/EQUAL lhs rhs) = T)`. `guard_has_box` establishes that an accepted tree has a nonempty box. |
| Compile one node or reverse a relation | `compileStep` accepts `Children box` indexed by the supplied child endpoints in order. `swapRelation` reverses a checked recipe under the same disjunct, as needed by `ASSUMPTIONS`. |
| Close a contradiction | `contradictionGuard` is the typed endpoint test. `refuteRelation` consumes the compiled relation. `lowerContradiction` composes both stages and yields a Level 1 appeal whose exact conclusion is `box.formula`'s formula. |

`witness_of_guard` and `contradiction_witness_of_guard` prove sufficiency
for the actual generated appeal. `Recipe.inputsOk` reads exact axiom and
theorem membership, arity and syntax at the Level 1 rule sites that need them.
These are contextual inputs to the builder. The structural source guard uses
term and hypbox arities plus the EqTrace fields. The proof of
`Recipe.witness_accepted` checks the primitive rule applications in Lean and
does not use a premise that the compiled appeal passes Level 1.
`derives_of_lower` and `derives_of_lower_contradiction` give the corresponding
`Level1.Derives` in the supplied context.

## Methods and proof inputs

| Method | Field checks and construction |
| --- | --- |
| PRIMARY, DIRECT-IFF | Find an ordered negative hypothesis with a binary EQUAL or IFF as its guts. Orient distinct operands by the source term order. Standardize that hypothesis to NOT of the guts. With `THEOREM-NOT-WHEN-NIL`, `THEOREM-NOT-T-OR-NOT-NIL` and PEQUAL transitivity, derive that either the hypothesis or its guts is non-NIL. `THEOREM-EQUAL-NIL-OR-T` or `THEOREM-IFF-NIL-OR-T` converts the guts to the exact relation. |
| SECONDARY | A non-NIL hypothesis term yields the ordered pair consisting of that term and quoted NIL. Use the propositional schema for `hypothesis = NIL` and `AXIOM-EQUAL-WHEN-SAME`. The reversed PEQUAL orientation uses `THEOREM-COMMUTATIVITY-OF-PEQUAL`. |
| NEGATIVE-IFF | A negative hypothesis yields the ordered pair consisting of its guts and quoted T. Guts that quote a non-NIL object are excluded. Standardize the hypothesis as above and use `THEOREM-IFF-T-WHEN-NOT-NIL`. |
| TRANS1, TRANS2, TRANS3 | Require exactly two ordered children with, respectively, joined endpoints, a shared left endpoint, or a shared right endpoint. TRANS2 reverses the first child and TRANS3 reverses the second. EQUAL parents require two EQUAL children. IFF parents promote any EQUAL child with `THEOREM-IFF-FROM-EQUAL` and use the chosen EQUAL or IFF transitivity clause. |
| WEAKENING | Require one child with identical endpoints and an IFF parent. An EQUAL child uses `THEOREM-IFF-FROM-EQUAL`. An IFF child supplies its appeal directly. Both use the same hypbox. |

The negative encodings are `(NOT x)`, `(IF x NIL T)`,
`(EQUAL NIL x)`, `(EQUAL x NIL)`, `(IFF NIL x)` and `(IFF x NIL)`.
With two NIL operands the left-NIL encoding wins. Standardization uses
`AXIOM-REFLEXIVITY` for NOT, `DEFINITION-OF-NOT` and PEQUAL commutativity
for IF, and the selected `CLAUSE.THEOREM-STANDARDIZE-*` formula for each
EQUAL or IFF encoding. Reversing a relation uses its exact symmetry
theorem and PEQUAL transitivity. [Negative recognizer][negative] ·
[Standardization][standardize] · [TRANS1/2/3 tests][trans] · [WEAKENING test][weaken]

The four contradiction arms refute the compiled relation and cut against it
to produce the box formula. The IFF NIL/T case uses
`RW.EQTRACE-CONTRADICTION-LEMMA1`. EQUAL between unequal quotes uses
Level 1 `BASE-EVAL` and `THEOREM-NOT-T-OR-NOT-NIL`. For a complementary RHS,
the EQUAL case standardizes the RHS, transports
`THEOREM-INEQUALITY-OF-NOT-X-AND-X`, and applies `AXIOM-EQUAL-WHEN-DIFF`.
The IFF case standardizes the RHS, uses Level 1 binary functional equality,
then transports `THEOREM-NOT-X-AND-X-UNDER-IFF` using IFF symmetry and PEQUAL
transitivity. Both complementary arms require that the RHS decode as a
negative term with the LHS as its exact guts. [Contradiction recognizer][contradiction] ·
[Contradiction builder][refute]

## Ordering and source boundary

The comparator uses the pinned priorities for variable occurrences, function
occurrences and constant size. An applied lambda contributes one call and
counts only its actuals at these priorities. Ties compare the encoded term
objects, including the lambda formals and body, by natural, symbol and
lexicographic cons order. The symbol comparison uses the Level 1 symbol
names. `ordered_of_guard` and `term_less_asymm` state the guard check and its
asymmetry in Lean. [Term order][order] · [Object order][object-order]

The typed interface starts after decoding. It represents method identity,
Boolean mode, endpoint terms, ordered children and the two proper hypbox
lists. Raw ACL2 cons layout, dotted list tails, package identity and ACL2
objects outside the Level 1 natural/symbol/cons domain are outside this
interface. `termCompare` ports the ordering on that domain. Equivalence to a
raw ACL2 decoder is outside the proved contract. The typed subtrees contain
no extras field, matching the source EqTrace structure.

## Typed dispatcher integration

The wiring is staged on the ordered CCStep adapter in [#7023][level8] at
`886b87ff4b300493dac6d5673d23facf9e745bae`. The shared hypbox definitions
move to `Level8.Hypbox.Defs` so both the trace and EqTrace validators use
the same formulas without an import cycle.

- The ASSUMPTIONS constructor carries its EqTrace in extras and has zero
  trace children. The EqTrace must have the same mode, reversed endpoints,
  and validate against the trace's ordered hypbox. The compiler reverses the
  proved relation under that box. `AssumptionsFacts` records the exact inputs
  to the EqTrace recipe and the final reversal. This case adds no forced
  proof, so surrounding trace children keep their source order and
  last-occurrence deduplication. `Trace.compile_accepted` and
  `compile_trace_lower` cover the case. [Source recognizer][assumptions] ·
  [Source compiler][assumptions-bldr]
- A contradiction CCStep validates the recursive EqTrace and its contradiction
  arm. The witness proves the ordered hypbox and then expands by the
  original term. When both lists are nonempty, associativity restores
  `(literal term ∨ left) ∨ right`. `ccstep_contradiction_witness` proves
  acceptance of this witness from the source guard and
  `CcStepContradictionFacts`. `ccstep_contradiction_lower` gives the same
  result through the singleton `RW.CCSTEP-LIST-BLDR` path. Its source guard
  fixes the exact conclusion and requires an empty child list. [Source CCStep
  recognizer][ccstep] · [Source expansion and grouping][ccstep-bldr]

`compileCcsteps_of_contradiction_head` proves sufficiency with any of the
four contradiction arms at the head of a compatible rewrite chain. It
takes the typed source guard, the adapter's `TraceArities`,
`CcStepContradictionFacts` for the head, `rewriteFacts` for every later
step, and a checked forest in the same context. The head uses no residual
slot and contributes no forced formula. The existing `RulePremises.split`
and `split_claims` preserve the tail's last-occurrence-deduplicated forced
segment. The ordered fold uses the contradiction's exact original goal
as the checked residual of the first rewrite, then continues with each
successive rewrite's original goal. The theorem returns the specific
`compileCcsteps` output and its Level 1 acceptance at the list's final
original goal.

The adapter also proves list sufficiency for open rewrite heads and all
quoted and nonquoted obvious heads with their selected context facts.
The raw public wrapper's definition and axiom memberships, arity and
trace environment checks, and full source obligation closure belong to
the cumulative Level 8 adapter. [Nonquoted head proofs](milawa-level8-obvious-ccstep.md) ·
[Source public guard][ccstep-check]

The warn-strict fixtures are `Level8.EqTrace.Tests`,
`Level8.EqTrace.AssumptionsTests`, `Level8.EqTrace.CcStepTests`,
`Level8.Tests`, and `Level1.Tests` under `Silmaril.Logic.Milawa`. They use
kernel `decide` and audit the public theorems.

[level1]: https://github.com/hiloopai/silmaril-lean/pull/7005
[level8]: https://github.com/hiloopai/silmaril-lean/pull/7023
[dispatch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/eqtrace-okp.lisp#L47-L89
[formula]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/eqtrace-okp.lisp#L283-L291
[compiler]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/eqtrace-compiler.lisp#L49-L76
[hypbox]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/hypboxp.lisp#L167-L180
[negative]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/basic.lisp#L108-L165
[standardize]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/basic-bldrs.lisp#L145-L189
[trans]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/transitivity-eqtraces.lisp#L41-L298
[weaken]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/weakening-eqtrace.lisp#L84-L96
[contradiction]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/contradictionp.lisp#L42-L69
[refute]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/contradiction-bldr.lisp#L212-L255
[order]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/term-order.lisp#L718-L741
[object-order]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/utilities/total-order.lisp#L40-L91
[assumptions]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-recognizers.lisp#L228-L249
[assumptions-bldr]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-compilers.lisp#L429-L444
[ccstep]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L111-L132
[ccstep-bldr]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L757-L785
[ccstep-check]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccstep-check.lisp#L79-L106
