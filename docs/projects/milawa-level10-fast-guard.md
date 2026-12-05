# Milawa Level 10 FAST plan guard

The production checker uses `Level10.Mixed.crewriteGuard` and calls
`Level10.Live.claimsGuard` with the caller's arities, axioms and theorems,
and the selected world's ordered definition spine. An inherited Level 8
GROUND node still reads the envelope definitions. The FAST proof compares
the same accepted plans with a summary fold over the live step producer.
[Wrapper context](milawa-levels-9-10-wrappers.md)

## Pinned acceptance

The pin is ACL2 8.7 at `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.

| Source check | Typed representation |
| --- | --- |
| Method, extras tuple and FAST plan shape | The local mixed constructor selects the compiler. `Live.Plan.record = none` represents the FAST slot with NIL CCSteps. The original clause must be nonempty. The prime and forced goals use typed lists. |
| Selected world and arities | The enclosing checker validates all worlds. Lookup selects the first index. The plan arity check reads the original terms from the live arity table. |
| FAST plan consistency | Compare the declared prime to NIL on closure and to the reversed done list otherwise. Compare the forced vector after retaining the last occurrence of each formula. Both are exact list equalities. |
| Conclusion and immediate subproofs | The conclusion is the original clause formula. The child vector has the residual first when open, then the exact deduplicated forces. When closed it is just the forces. |

The local guard accepts a manually supplied FAST plan whose result is
unchanged. The tactic constructor compares the reversal of the open prime
with the original clause and emits a different plan, FAIL, when they are
equal. The mixed compiler accepts a supplied FAIL plan through
`.crewriteFail` and forwards the sole original-clause proof. That guard
checks world lookup, clause arities and exact formula equality.
[FAIL compiler contract](milawa-levels-9-10-wrappers.md#predecessor-and-local-boundaries)
Raw tuple and symbol decoding, including atomic Lisp tails and
package-aware symbol identity, are separate codec work.
[Plan constructor][make] · [Plan checks][plan] · [Compiler guard][guard]

## Verified computation

The source fast recurrence returns a closure flag, a clause prime and an
ordered list of forced occurrences. It prepends each step's forces to the
accumulator, including at an obvious closing step. A contradiction step
adds no forces. The prime is empty on closure and otherwise is the
reverse-order done list. The source proves all three projections against
its own slow CCStep record. Both pinned term entry points ignore the
legacy `rwn` argument and use the separate backchain and rewrite limits.
[Fast recurrence and projection theorems][fast] · [Slow entry][slow-term] · [Fast entry][fast-term]

`Level10.Live.Fast.sweep_projection` proves these three projections for
the Lean summary recurrence over the actual typed step producer. It
includes propagation of an unsupported step as `none`. The shared step
producer supplies the RHS and forces. The summary recurrence accumulates
no CCStep list.

`structure_of_compute` derives the schedule, original clause formula,
formula syntax, residual formula and compatibility chain from the
computed record. `claimsGuard_iff` then characterizes the real typed
FAST guard by the selected world, original-term arities, a nonempty
computed batch with its per-step trace checks, and exact summary and
claim-vector equality. These trace checks are executable in the
current checker. Existing mixed soundness constructs a checked Level 1
witness for accepted nodes. [Typed live fragment](milawa-live-rewrite.md)

## Bounded forcing and the cache

In positive-budget relief, the pinned fallback forces with the recursive
`goal-cache`. A forced T write preserves the block bit. Success and
ordinary failure clear it only when the current hypothesis installed
the block. `finishBackchain_forced`, `finishBackchain_preserves_block`,
`finishBackchain_success`, and `finishBackchain_miss` state these
branches of the actual live operation.

The fixture reaches a capped forced hypothesis in the first argument of
a clause literal. The block prevents storing a nonconstant rewrite of
`G(A)` at limit zero. The second argument then rewrites `G(A)` at
limit one, continuing from `K(A)` to `A`. The old implementation
reused the low-limit cache entry. The repaired mixed checker accepts
the new residual with the same forced child and checks a Level 1
witness. It rejects the old residual.
[Pinned relief][relief] · [Cache write][cache]

## Variable and quoted-constant fast steps

`Level10.Live.Fast.Atomic.lookup_ofSlow` proves the first ordered lookup
on the image of an EQUAL or IFF assumption table. A fast row contains
its representative and ordered RHS members. The variable arm checks
that each slow spoke has its row's representative as LHS, as in the
source EQSET invariant. The quoted-constant arm uses the depth gate
and canonical quoted result. Both compute their RHS and empty force
vector without building a slow rewrite trace.
[Fast row lookup][fast-lookup] · [Fast assumption trace][fast-assumption]
· [Term branch definitions][slow-term-branches]

`Atomic.takeStep_image` compares these fast steps with the actual
live evidence producer. It includes the contradiction shortcut.
The step starts at the image of the database returned by
`Assumptions.fromBox`. The independent fast assumption updates,
including ordered joins and the first-contradiction computation, are
open. `Atomic.sweep_eq` lifts every completed sweep to the live summary
with the exact reversed prime and force vector. A reached compound
term without a contradiction reports the supported-domain boundary.
The production checker continues to use the live witness and guard.
[Fast step image][fast-step] · [Fast clause recurrence][fast]

## Remaining evaluator correspondence

The Lean theorem compares the two recurrences using the same live step
producer. A source equivalence still needs a correspondence at each
reached todo/done box. On an open step it must identify the rewritten
term. On every step it must identify closure and all forced occurrences
in order. The pinned ACL2 projection theorems can then be composed with
the Lean sweep theorem. The source also proves properties of its slow
traces that would have to be transported to the typed per-step checks.

- Reached syntax restrictions use the ordered typed evaluator for
  definitions, depth and grounding. NIL and ordinary evaluation failure
  continue candidate search. Reached arithmetic hard errors fail
  closed. Equality with the source fast trial still needs the ordered
  rule/substitution decision, limited bit and cache image.
  [Typed syntax path](milawa-live-rewrite.md#rule-syntax-restrictions) ·
  [Restriction recurrence][restrictions] · [Syntax evaluator][syntax]
- Ordinary GROUND distinguishes a reached addition hard error at or
  above 2³⁰ from a miss. The scoped live adapter preserves successful
  checked evaluation. On a miss it visits eager operands left to right
  before operator dispatch, including the tail after an ordinary miss.
  It visits only the selected IF arm and follows the first live
  definition and substituted lambda bodies at decremented depth.
  `GroundRuntime.attempt_join` recovers the landed evaluator's optional
  value. `tryGround_quoted_add` gives the exact trace below the bound
  and the hard error at or above it. The mixed fixture rejects the
  formerly accepted unchanged FAST residual, checks both live levels at
  a nested overflow, and checks witnesses when an overflow arm is
  unreachable. [Numeric primitive][primitive] · [Generic evaluator][ground]
- The common decoded domain needs matching ground evaluation, symbol
  and term order, table lookup and assumption state. The current
  ground evaluator constructs checked witnesses on the typed
  object domain. The raw ACL2 object and package domain is wider.
  [Generic evaluator][ground]

[make]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-world.lisp#L97-L152
[plan]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-world.lisp#L154-L270
[guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-world.lisp#L873-L900
[fast]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/fast-crewrite-clause.lisp#L477-L600
[slow-term]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/crewrite.lisp#L2613-L2633
[fast-term]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/fast-crewrite.lisp#L1368-L1387
[restrictions]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/controlp.lisp#L291-L329
[syntax]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/syntax-evaluator.lisp#L47-L300
[relief]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/crewrite.lisp#L659-L698
[cache]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/cachep.lisp#L742-L765
[ground]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/evaluator.lisp#L64-L153
[primitive]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/utilities/primitives.lisp#L190-L205

[fast-lookup]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/fast.lisp#L280-L363
[fast-assumption]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/fast-traces.lisp#L706-L767
[slow-term-branches]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/crewrite.lisp#L249-L268
[fast-step]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/fast-crewrite-clause.lisp#L143-L225
