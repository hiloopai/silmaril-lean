# Milawa Level 8 mixed checker

The typed checker combines the [Level 8 envelope][wrapper-staging], the
[thirteen-method trace compiler][consolidation], and the
[nonquoted obvious CCStep witnesses][obvious]. The source pin is ACL2 8.7
at `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`. The source auxiliary
checker applies the current step guard, then checks every child using
Level 8. [Pinned Level 8 dispatcher and recursion][source]

## Checking and witnesses

`Mixed.sourceStep` selects a step by method and typed extras. The two
local guard equalities identify the checks with the existing
`RuleAppeal.sourceGuard` on the same ordered claims. The other methods
use the concrete Level 7 step, including its Level 6 dispatch and
Level 1 fallback. Children always go through `Mixed.checkTree`, so a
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
The inherited case discharges the concrete Level 1 step contract
directly with `Level1.Derives.step`. `Mixed.check_sound` proves model
validity under the Level 1 compatibility and context-satisfaction
hypotheses.

## Context facts and scope

The live wrapper tables already include every axiom and theorem leaf
of the selected EqTrace recipes. The recursive typed guards supply
the arities of the endpoints and ordered hypotheses. Their term
well-formedness gives substitution syntax, and the wrapper's fixed
NOT/1, EQUAL/2, IFF/2, and IF/3 arities cover the formulas and terms
introduced by the builders. These are the typed counterparts of the
pinned builder obligations and arity hypotheses.
[ASSUMPTIONS source][source-assumptions]
[Contradiction source][source-contradiction]

`assumptions_facts_of_guard` covers the selected recipe including its
final reversal. `ccstep_contradiction_facts_of_guard` covers the selected
hypbox recipe including both constant and both complementary refutations.
Neither proof requires checking a generated appeal. The existing
`EqTrace.Recipe.inputsOk` checks remain executable and
`Mixed.checkStep_eq_sourceStep` proves their redundancy under the live
wrapper context, including nested traces and ordered CCStep lists.
[EqTrace recipe contracts](milawa-level8-eqtrace.md)

The compiler pin covers 13 of 19 trace methods. This topic excludes
`UREWRITE-RULE`, `CREWRITE-RULE`, and the four
`{UREWRITE,CREWRITE}-IF-{SPECIALCASE-SAME,GENERALCASE}` tags.
The [full nineteen-tag consolidation][full-consolidation] uses the same
EqTrace implementation. Both local call-site proofs also build with
that compiler and the inherited context definitions. Extending this
mixed adapter to all 19 tags requires the corresponding live World
and theorem-table facts in its local witness proof.
The inherited path covers Level 7, Level 6, and Level 1. Full Level 2–5
dispatch and correspondence to raw ACL2 appeal and context objects
remain open. [Pinned trace environment dispatcher][trace-dispatch]

## Verification

`Mixed.Tests` exercises both local methods on both sides of inherited
steps, including a Level 7 split. It also checks exact forced and
residual order, malformed tags and envelope fields, envelope definition
selection for GROUND, ASSUMPTIONS, a contradiction head, and nonquoted
obvious closure.

```sh
lake build --wfail +Silmaril.Logic.Milawa.Level8.Mixed.Tests
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true \
  Silmaril/Logic/Milawa/Level8/Mixed/Tests.lean
```

[wrapper-staging]: https://github.com/hiloopai/silmaril-lean/commit/e623eae74047a1450dcb96c42690930a3becaa3a
[consolidation]: https://github.com/hiloopai/silmaril-lean/commit/f82918f7260eb4377ef784c1c954f4faed1a06ce
[obvious]: https://github.com/hiloopai/silmaril-lean/commit/28cd8da26298be074f8aad3abab7924fc3111db1
[full-consolidation]: https://github.com/hiloopai/silmaril-lean/commit/0292ee72b6d9db836d85538409e661ed4a6aee94
[source]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level8.lisp#L42-L131
[trace-dispatch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/trace-okp.lisp#L43-L81
[source-assumptions]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-compilers.lisp#L438-L487
[source-contradiction]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/contradiction-bldr.lisp#L256-L308
