# Cumulative Milawa Level 11 delivery

The delivery starts at the verified #7116 FAIL head
`2dd035607c7c2f338b0a1482b4049f0f199c36a6`. Its upper input is #7150
at `8f9abc7e5c3dcb36a7dbfa836da08be640e1a887`, carrying the
original skeleton, INDUCT and FERTILIZE, both conditional substitutions,
both destructor methods, DISTRIBUTE-ALL, both SPLIT methods, the
cumulative envelope, both standalone pairs of rewrite methods, and the
WATERFALL additions. The upper commits retain their order and provenance.
The typed GROUND contract from #7174 at
`4be46109d07cd492ff7a6e29c88573eafba1dc8d` is a separate review commit.
The lower changes already in #7116 occur once. The ACL2 8.7 source pin
is `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
[Verified lower pin][lower] · [Upper topic][upper] · [Milawa notice](../../../NOTICES/milawa/LICENSE.md)

## Reachable concrete methods

`Level11.Mixed.sourceStep` dispatches `TACTIC.COMPILE-SKELETON` to
the ordered typed history guard and forwards other methods through
the concrete Level 10 dispatcher. Descendants run at active Level 11.
`Mixed.check_witness` gives a checked Level 1 appeal in the original
caller context from concrete acceptance. `Mixed.check_sound` adds the
ordinary interpretation premises. The standalone runtime compiler's
`runtimeSupported` contract is a separate entry point.
[Pinned outer dispatcher][level11] · [Typed envelope](milawa-level11-envelope.md)

The inherited Level 10 `RW.CREWRITE-CLAUSE-PLAN-BLDR` FAIL arm
accepts a decoded plan when the named world exists and the nonempty
clause is well formed at the caller's arities. The conclusion and the
one ordered child claim must be the original clause formula. The
compiler returns that checked child in the caller's context.
`Level11.Mixed.InheritedFailTests` exercises this route through
`LEVEL11.PROOFP`, including rejection for a missing world, a missing
or duplicate child, and an unproved child. [FAIL guard and witness][fail-handoff]

`Level11.Mixed.DispatchTests` exercises the actual mixed outer wrapper
for all 24 exported named tactic arms and the NIL history base. It
compares the fixture's constructor tags in source order against the
exported inventory. This table matches each source arm with its checked
typed path. The separate live fixtures exercise the WATERFALL submethods
and the restricted lower producers.
[Pinned transition dispatcher][source-dispatch] · [Pinned compiler dispatcher][source-compile]

| ACL2 arm | Reachable checked path and typed scope |
| --- | --- |
| NIL | Original goal vector and ordered child claims. The witness selects a checked appeal of a member original claim. |
| CLEANUP | `cleanupSourceOk` checks the recomputed normalization and retention order. The cumulative tables supply the discharge facts, including for empty residuals. |
| CONDITIONAL-EQSUBST, CONDITIONAL-EQSUBST-ALL | Both `ConditionalEqsubst.sourceStepOk` variants. Consume one correctness claim and the exact applicable and replacement positions, with FIRST preserving its actual tail. |
| CREWRITE-ALL, CREWRITE-FIRST | `Conditional.mixedAllOk` and `mixedFirstOk` use the selected world and exact typed records. FIRST checks optional prime, tail, then per-plan forces. ALL consumes residuals and the last-occurrence-deduplicated force pool, restoring every per-plan occurrence. A source-declared FAIL row preserves its residual without evaluating the rewriter. |
| ELIM-FIRST, ELIM-ALL | Both `Elim.sourceStepOk` variants. The pinned selector uses the old clause and extras alist. Checked clause construction preserves row order and the FIRST tail. |
| DISTRIBUTE-ALL | `Distribute.sourceOk` over proper typed clause spines. Both hypothesis orientations use the checked FERTILIZE builder. The standalone splice model retains terminal atoms the mixed syntax cannot represent. |
| FERTILIZE | `Fertilize.sourceStepOk` checks both equality orientations and the exact selected replacement. The wrapper projects the registered equality transport facts. |
| GENERALIZE-ALL, GENERALIZE-FIRST | Both typed freshness and replacement guards, with FIRST requiring a changed head and preserving the ordered tail. The backward witnesses use checked instantiation. |
| INDUCT | `Induct.sourceStepOk` checks measure arities, tests, substitutions and exact ordered goal rows. The cumulative wrapper projects the source formula compiler facts. The mixed fixture kernel-checks construction of the original Level 1 witness from acceptance. |
| SPLIT-ALL, SPLIT-FIRST | `Split.Level7Adapter` checks lifting, split bounds, exact lengths and row order. Landed Level 7 gives existential checked witnesses, including empty rows. |
| UREWRITE-ALL, UREWRITE-FIRST | `Unconditional.allOk` and `firstOk` recompute the forward order. The Level 9 position builder consumes the whole forward clause even with obvious literals. ALL permits unchanged rows while requiring whole-vector progress. FIRST preserves the actual tail. |
| USE | `useSourceOk` checks the typed Level 1 extras appeal and prepended negated-formula term. The bridge removes the literal using the checked formula compiler. |
| WATERFALL | `Waterfall.sourceOk` compares whole recomputed records and ordered root and STOP frontier lists. Checked submethods are STOP, SPLIT, NOLIFT-SPLIT, and restricted UREWRITE, CREWRITE and CREWRITE-ONCE. |
| SIMPLE-CHANGE-WORLD, E/D, CREATE-THEORY, RESTRICT, UPDATE-NOEXEC, CHEAPEN | Each typed world projection checks the fields read by that source guard and requires identical ordered goals. The proof vector passes through verbatim. The outer wrapper validates supplied worlds independently. |

## Exclusions and lower dependencies

- **SKIP-ALL and SKIP-FIRST** appear in the executable ACL2 transition and
  compiler bodies. Their branches are commented out in both export
  bodies. They would construct bare SKIP appeals for arbitrary omitted
  goals, with empty subproofs and extras. The typed export has neither
  tactic arm and the inherited mixed checker rejects a bare SKIP appeal.
  The cumulative registration inventory still follows the pinned
  obligations. [SKIP builder][skip-builder] · [Source transition][source-dispatch] ·
  [Source compiler][source-compile]
- **Capped forcing** uses the verified cache correction at `998ebed1a6`.
  The Level 11 regression checks the corrected FAST summary and
  standalone hint, then the matching fast and slow WATERFALL plans.
  It rejects the prior cached residual and reordered child claims.
  The conditional tactic constructor admits this corrected case.
- **Ordinary GROUND** uses the repaired runtime from #7154 through
  #7116. Both standalone rewrite pairs and the WATERFALL rewrites use
  the selected-world runtime on reached typed calls. The runtime handles
  nested terms, evaluated operands, and terms reached through selected
  definition bodies or ordinary rules. A reached addition at or above
  2³⁰ aborts the live attempt. A returned unchanged UREWRITE row or
  checked CREWRITE tactic FAIL continues the WATERFALL strategy.
  A supplied CREWRITE-ALL FAIL row passes its checked residual through.
  [GROUND contract and fixtures](milawa-level11-waterfall.md#ground-outcomes)
  [Runtime repair pin][ground-repair] ·
  [Verified lower boundary](milawa-level10-fast-guard.md#remaining-evaluator-correspondence)
- **Raw source and general recurrence correspondence** remain scoped.
  The mixed grammar consumes typed appeals, proper goal vectors,
  decoded tactic extras and symbol-named rewrite theories. Raw
  package-aware symbols, arbitrary quoted objects, improper goal
  spines, and raw slow WATERFALL trace and conditional plan decoding
  have no general mixed decoder. The rewrite proofs establish
  checked typed output. General equality with ACL2's separate fast
  evaluator is still pending. Reached syntax evaluator hard errors
  abort the local producer. Live contexts use the selected world's
  ordered definitions, and inherited Level 8 GROUND uses the supplied
  envelope definitions. [WATERFALL scope](milawa-level11-waterfall.md) ·
  [World projections](milawa-world.md) · [Live lower scope](milawa-live-rewrite.md)

[lower]: https://github.com/hiloopai/silmaril-lean/tree/2dd035607c7c2f338b0a1482b4049f0f199c36a6
[fail-handoff]: https://github.com/hiloopai/silmaril-lean/pull/7116#issuecomment-7343369750
[upper]: https://github.com/hiloopai/silmaril-lean/pull/7150
[ground-repair]: https://github.com/hiloopai/silmaril-lean/pull/7154
[level11]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level11.lisp#L41-L57
[source-dispatch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L291-L341
[source-compile]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L403-L472
[skip-builder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/skip.lisp#L41-L89
