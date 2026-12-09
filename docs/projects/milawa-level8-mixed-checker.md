# Milawa Level 8 mixed checker

The typed checker combines the [Level 8 envelope][wrapper-staging], the
[nineteen-method trace and CCStep compiler][consolidation], and
[the cumulative Level 7 checker][level7]. The source pin is ACL2 8.7 at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`. The source auxiliary checker
applies the current step guard, then checks every child using Level 8.
[Pinned Level 8 dispatcher and recursion][source]

## Checking and witnesses

`Mixed.sourceStep` selects a step by method and typed extras. The two
local guard equalities identify the checks with the existing
`RuleAppeal.sourceGuard` on the same ordered claims. The other methods
use the landed concrete Level 7 step, with its cumulative Levels 1–6
dispatch. Children always go through `Mixed.checkTree`, so a
Level 7 split can consume a Level 8 result, and a local Level 8 node can
consume an inherited result. The envelope checks the exact outer and
core claim, the definition list, the fixed axiom and theorem
memberships, and the first-binding primitive arities.
[Wrapper envelope](milawa-level8-wrapper.md)

The trace guard requires the exact trace formula and its ordered
deduplicated forced claims. The CCStep guard requires the last
original goal, a compatible terminal-first chain, and the ordered
premises. An open head needs a residual before the forced claims.
A quoted, nonquoted obvious, or contradiction head has no residual.
The proof reconstructs an ordered list of checked Level 1 children
with those exact claims. `compile_trace_witness` and
`compile_ccsteps_witness` show that the existing compilers return an
appeal accepted in the original context. The compilers see the
envelope definition spine and the live arities, axioms and theorems.
The same lower appeal checks with the caller's definition spine
because the primitive Level 1 checks read only the arity, axiom and
theorem tables. [Trace and CCStep contracts](milawa-level8.md)

`Mixed.check_witness` proves the exact claim has a checked Level 1
appeal for every success of the wrapped checker. It uses structural
induction over the active Level 8 tree and its ordered child lists.
The inherited case calls `Level7.step_derives` with the projected
envelope context and the ordered child derivations. `Mixed.check_sound` proves model
validity under the Level 1 compatibility and context-satisfaction
hypotheses.

## Context facts and scope

The envelope's exact tables entail the primitive arities and static
facts used by the supported trace recipes, literal substitution, and
quoted or nonquoted obvious closure. For `ASSUMPTIONS` and CCStep
contradiction, `assumptions_facts_of_guard` and
`ccstep_contradiction_facts_of_guard` derive the selected EqTrace recipe
inputs from the typed source guards and the projected Level 6 context.
The inherited tables supply the exact leaf memberships. The recursive
guards supply substitution syntax and arities. The Boolean checker
runs the source-field guards and active tree recursion. Recipe-input
validation and final Level 1 appeal checking are consequences proved
for the witness. [EqTrace recipe contracts](milawa-level8-eqtrace.md)

All 19 trace tags have typed guards and witness productions. For
`UREWRITE-RULE` and `CREWRITE-RULE`, the guard checks the actual rule
formula in the live theorem table, rule and substitution arities, and
the ordered instantiated hypotheses when present. The four rewrite-driven
IF cases check the precise test and arm terms, modes and hypboxes. The
envelope's ordinary theorem gates supply the static conversion and IF
schemas. [Pinned trace environment dispatcher][trace-dispatch]

Acceptance is stated for typed appeals. Raw ACL2 symbol identities,
quote and term representations, table and tuple shapes, and dotted
list tails need a correspondence theorem. GROUND and inherited base
evaluation use the Level 1 object domain and its guarded primitive
arithmetic. The result certifies accepted typed claims in the supplied
context. [Raw codec obligations](milawa-level8.md#raw-codec-obligations) ·
[Primitive domain](milawa-level1.md#source-pin-and-rule-coverage)

## Verification

`Mixed.Tests` exercises both local methods on both sides of inherited
steps, including a chain through all inherited levels. It exercises
both rule tags and all four rewrite-driven IF tags through both local
builders, exact forced and residual order, malformed tags and envelope
fields, envelope definition selection for GROUND, ASSUMPTIONS, a
contradiction head, and nonquoted obvious closure.

```sh
lake build --wfail +Silmaril.Logic.Milawa.Level8.Mixed.Tests
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true \
  Silmaril/Logic/Milawa/Level8/Mixed/Tests.lean
```

[wrapper-staging]: https://github.com/hiloopai/silmaril-lean/commit/e623eae74047a1450dcb96c42690930a3becaa3a
[consolidation]: https://github.com/hiloopai/silmaril-lean/commit/0292ee72b6d9db836d85538409e661ed4a6aee94
[level7]: https://github.com/hiloopai/silmaril-lean/commit/8b18f0d09b1921c57d45b1dddfd22797a87630cc
[source]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level8.lisp#L42-L131
[trace-dispatch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/trace-okp.lisp#L43-L81
