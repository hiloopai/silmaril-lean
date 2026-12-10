# Milawa Level 8 GROUND

This slice ports `RW.GROUND-TRACEP`, `GENERIC-EVALUATOR` and the proof
construction needed for `RW.COMPILE-GROUND-TRACE` from ACL2 8.7 at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`. It starts from the GROUND
dependency identified in the Level 8 draft at
`9572aa05b17920772258084b4b809f1dfbf4367b`. [Level 8 draft][draft] ·
[GROUND recognizer][recognizer] · [Evaluator][evaluator] ·
[Evaluator builder][builder] · [Trace compiler][compiler] ·
[Upstream notice](../../../NOTICES/milawa/LICENSE.md)

## Evaluator and context

- `Ground.eval ctx depth term` returns the quoted object or fails.
  `Ground.evaluate` also retains the typed evaluation operations used by
  the compiler. Both validate the input's groundness, syntax and registered
  arities. This includes the untaken IF arm. Lambda bodies are scoped to
  their own formals. [Groundness][groundness] · [Trace guards][traceguards]
- Depth zero fails for every term, including a quote. A positive depth is
  shared by each ordered actual, the IF test and its selected arm. Each
  named definition body or applied lambda body uses depth minus one.
  Eager calls and applied lambdas evaluate all actuals in source order.
  The empty argument list succeeds. `IF` tests specifically for quoted
  NIL, so a natural zero selects the then arm. [Evaluator][evaluator]
- The pinned initial arity table selects primitives, and `Level1.baseEval`
  computes their result. A primitive name takes precedence over every
  definition of that name. Wrong primitive arity or primitive evaluation
  failure cannot fall through to a definition. [Primitive table and evaluator][base] ·
  [Level 1 object domain](milawa-level1.md#source-pin-and-rule-coverage)
- `Context.definitions` is an ordered environment. Lookup uses the first
  matching name and pairs its ordered, distinct variable formals with the
  evaluated actuals for simultaneous substitution. Every registered
  definition must have a body closed over its formals and an equation
  well formed in the live arity table. Each exact equation must be in
  `ctx.axioms`, including unused definitions and later entries for the
  same name. An equation in `ctx.theorems` alone fails this check.
  [Definition shape][definitions] · [Lookup][lookup] · [Wrapper context][wrapper]

## Trace witness and integration

A `Ground.Step` carries the shared `TraceHeader` and a natural depth. Its
type represents the GROUND tag and empty subtrace list. `Step.sourceGuard`
checks the header, evaluates the LHS and compares the exact expected RHS.
`Step.sourceGuard_iff` exposes that comparison as a proposition.
`Ground.level.check` adds the explicit local Level 1 recipe requirements in
`proofFactsGuard`. Acceptance runs the evaluator and context checks.
`Ground.reduce` separately produces the appeal.
[Recognizer][recognizer] · [Compiler obligations][compiler]

`Evaluation.appeal_accepted` proves that the exact appeal built from a
successful evaluation checks in the same `Context` with conclusion
`PEQUAL(lhs, QUOTE(value))`, given `ProofFacts`. The proof composes ordered
Level 1 congruence with primitive evaluation, live axiom instantiation,
beta reduction, or the source IF selection axioms. Applied lambda
congruence descends through the body with pairwise-equal substitutions and
joins two beta reductions. Only the selected IF arm contributes an
evaluation proof. [Evaluator proof recipes][builder] · [IF axioms][if-builder]

`Step.Result.appeal_accepted` preserves the source trace result forms
and wraps the relation in the exact existing `Hypbox.formula` when present.

| Result mode | Required RHS | Level 1 construction |
| --- | --- | --- |
| EQUAL | Exact quoted value | `AXIOM-EQUAL-WHEN-SAME` |
| IFF with NIL or T | Exact quoted value | `THEOREM-IFF-FROM-PEQUAL` |
| IFF with any other non-NIL value | Quoted T | Prove non-NIL via `THEOREM-SUBSTITUTE-INTO-NOT-PEQUAL`, then use `THEOREM-IFF-T-WHEN-NOT-NIL`. |

`Ground.level_refines` and `Ground.level_contract` expose same-context
refinement and derivability for the local level. The isolated Ground
modules can be cherry-picked onto the integration branch independently of
other trace methods. The recursive guard can import
`Silmaril.Logic.Milawa.Level8.Ground.Evaluator.Defs`, which depends only on
Level 1. It combines `Ground.recognizes ctx depth lhs rhs iffp` with the
existing header arity check. `Ground.Step.sourceGuard_fields` proves
this is the same check as `Step.sourceGuard`. The compiler can construct
`Ground.Step.mk header depth`, use `step.sourceGuard ctx` as its local
guard and add no forced formulas for that leaf. Under `Ground.ProofFacts
ctx`, the successful `step.evaluate ctx` result supplies
`result.appeal facts` and its exact Level 1 acceptance theorem. A caller
using the full local guard can use `Ground.reduce` and
`Ground.reduce_accepted`. [Source trace dispatch][traceguards] ·
[Source recursive compilation][recursive]

The [Level 8 consolidation](milawa-level8.md#congruence-and-remaining-builder-interfaces)
uses this interface in the recursive guard and in both local entry points.

## Boundaries

- The evaluator rejects unknown named functions when reached, failed
  actuals or selected branches, invalid arities or scopes, exhausted
  depth and any dead or ill-formed registered definition. The standalone
  primitive addition bound is inherited from Level 1. Sums at or above
  `2^30` fail closed. Object values use the existing Level 1 naturals,
  symbols and cons cells. [Evaluator][evaluator] ·
  [Level 1 object domain](milawa-level1.md)
- The local proof guard requires EQUAL/2, IFF/2 and IF/3 and the full
  listed set of local recipe formulas, even for a run that only uses a
  subset. It covers this typed GROUND slice. The source's full Level 8
  context obligations, raw trace and wrapper codecs, and correspondence
  with raw ACL2 inputs remain outside it.
  [Wrapper][wrapper] · [Level 8 draft][draft]

## Verification

```sh
lake --no-ansi --fail-fast build --wfail \
  +Silmaril.Logic.Milawa.Level1.Tests +Silmaril.Logic.Milawa.Level8.Tests \
  +Silmaril.Logic.Milawa.Level8.Ground.Tests
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true \
  Silmaril/Logic/Milawa/Level8/Ground/Tests.lean
```

[draft]: https://github.com/hiloopai/silmaril-lean/blob/9572aa05b17920772258084b4b809f1dfbf4367b/docs/projects/milawa-level8.md
[recognizer]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/basic-recognizers.lisp#L190-L213
[evaluator]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/evaluator.lisp#L64-L160
[builder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/evaluator-bldr.lisp#L103-L221
[if-builder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/evaluator-bldr.lisp#L57-L88
[compiler]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/basic-compilers.lisp#L542-L638
[groundness]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/groundp.lisp#L45-L71
[definitions]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/definitions.lisp#L42-L64
[lookup]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/definitions.lisp#L122-L129
[base]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/base-evaluator.lisp#L41-L193
[traceguards]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/trace-okp.lisp#L43-L81
[recursive]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/trace-compiler.lisp#L43-L82
[wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level8.lisp#L254-L285
