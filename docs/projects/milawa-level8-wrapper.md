# Milawa Level 8 outer wrapper

The pinned ACL2 8.7 `LEVEL8.PROOFP` envelope contains the method
`LEVEL8.PROOFP`, an exact claim, an empty ordinary child list, and
the extras tuple `(defs core)`. `Wrapper.proofp` checks that
envelope, the context, the supplied definitions, the core appeal
shape, and exact claim equality before calling the supplied
cumulative auxiliary checker. `proofp_iff` states the typed guard
for those checks. [Source wrapper][wrapper] · [Typed definitions](../../Silmaril/Logic/Milawa/Level8/Wrapper/Defs.lean)

## Wrapper and local conditions

| Boundary | Pinned condition | Typed representation |
| --- | --- | --- |
| Global obligations | `level8.step-okp` registers `rw.compile-trace`, `rw.ccstep-list-bldr`, and `level7.step-okp`. The declared closure applies even to unused branches. | `SourceContext` requires the exact formula memberships in their respective tables. |
| Arity map | `MAPP ATBL` and first lookup cdrs `NOT/1`, `EQUAL/2`, `IFF/2`, `IF/3`. | Typed pairs supply the map shape. `Context.hasArity` keeps first-match lookup, including repeated keys. |
| Definitions | `DEFINITION-LISTP DEFS`, `LOGIC.FORMULA-LIST-ATBLP DEFS ATBL`, and `SUBSETP DEFS AXIOMS`. | `DefinitionsOk` checks the envelope definitions' shape, equation arities and exact equation membership. It uses the supplied definition list and caller tables. |
| Definition shape | A formula that equates a named call on distinct legal variables to a term whose free variables are among those formals. | The landed `Definition.shapeOk` checks the typed equation. The equation retains its exact supplied function name, formal order and body. |
| Core | `LOGIC.APPEALP CORE`, exact outer/core conclusion equality, and `LEVEL8.PROOFP-AUX CORE DEFS AXIOMS THMS ATBL`. | `CoreChecks` provides the core shape test, claim and auxiliary checker. `CoreChecks.level7` supplies the concrete shape and traversal for inherited Level 7 cores. |
| Trace methods | The two local tags take their own guards. They receive the same definitions, theorem table and arity table. Each guard checks its own shape, method validity, arities, environment and ordered premise claims. | `LocalEnvironment` passes those three arguments to `LocalChecks`. The witness premises of `LocalGuard.Sound` apply after acceptance. |
| Trace environment | `UREWRITE-RULE` and `CREWRITE-RULE` check rule arities, the exact rule formula in the theorem table, and substitution arities. The other tags take the default environment success arm. `GROUND` uses definitions in the method guard. | The trace environment predicates belong to the supplied local checks. |
| World arguments | The source adapter receives initial and all-world parameters and ignores both. | The Level 8 envelope takes the ambient context and the envelope's definitions. |

[Definition shape and lookup][defs] · [Appeal shape][appeal] · [Trace guard][trace] · [CCStep guard][ccstep] ·
[Trace environment dispatch][trace-env] · [Unconditional rule environment][u-env] · [Conditional rule environment][c-env]

The ordered definition spine can contain repeated function names.
Source lookup selects the first matching entry when a local guard
uses the definition environment. Every listed equation still has
to occur in the ambient axiom table. The outer check reads the list
in the envelope and tests membership in the caller's existing
`Context.axioms`.
[Definition lookup][defs]

## Obligation closure and projection

The declared trace builder references seven axioms and 31 theorems.
The CCStep list builder references seven axioms and 36 theorems.
Their union with Level 7 has seven axiom and 42 theorem memberships.
The delta contains two formulas.

| Source entry | Table | Formula |
| --- | --- | --- |
| `AXIOM-T-NOT-NIL` | Axioms | `T ≠ NIL` |
| `RW.COMPILE-NOT-LEMMA1` | Theorems | `IFF(X,Y) ≠ T ∨ NOT(X) = NOT(Y)` |

`checkContext_iff` states the exact Boolean membership and arity
condition. `SourceContext.toLevel7` proves the inherited predicate
and `checkContext_toLevel7` proves the Boolean projection.
`proofp_level7` projects acceptance of the same core and claim when
the envelope uses `CoreChecks.level7`. Level 8-only steps use the
new local branch interfaces. [Obligation registration][dispatch] · [Axiom][delta-axiom] ·
[NOT theorem][delta-theorem] · [Projection theorems](../../Silmaril/Logic/Milawa/Level8/Wrapper/Thms.lean)

The one-node theorem `step_derives` takes an ordered child-claim
vector and its same-context derivations. It calls the concrete
`Level7.step_derives` for inherited methods, using the context
projection and the supplied Level 6 predecessor contract. The
two new branches require the corresponding `LocalGuard.Sound`
proofs. The cumulative mixed Level 8 auxiliary traversal and
connections to the two concrete rewrite builders remain open.
[Level 7 proof interface][l7-pr] · [Level 8 local witness guide][l8-guide]

## Typed and raw boundary

Strings, natural arities, proper typed lists and the decoded
extras pair represent the source shape on shared terms and
formulas. Raw ACL2 symbol packages, quoted objects outside
`Object`, and ill-shaped tuples and table entries need a raw
decoder and a correspondence theorem. The source `DEFLIST`
predicates, `SUBSETP`, and `MAPP` stop at an atom. Consequently
even a non-NIL atomic tail can pass the wrapper's definition or
map tests. The typed lists store the consumed cons spine and
cannot retain the original atom. Outer ordinary children must
be NIL, and `LOGIC.APPEALP` requires proper core appeal tuples
and proper core child lists. The generic core hook leaves
recognition and recursion for mixed Level 8 cores to their
implementation. [Source list semantics][deflist] · [Subset and map helpers][utilities] · [Source appeal shape][appeal]

## Verification

```sh
lake build --wfail +Silmaril.Logic.Milawa.ClauseRules.Level7.Tests \
  +Silmaril.Logic.Milawa.World.Tests +Silmaril.Logic.Milawa.Level8.Wrapper.Tests
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true \
  Silmaril/Logic/Milawa/Level8/Wrapper/Tests.lean
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.Level8.Wrapper.Tests'
```

The independent source audit reads the pinned Lisp registration and
formula forms as text, follows local includes in order, and compares
the extracted formula memberships to the Lean tables in the kernel.
It also compares the literal source envelope, definition shape and
trace-environment forms. The checked fixtures exercise individual
gate deletion, first arity lookup, definition rejection, exact
wrapper shape, local selection and inherited one-step composition.

The following SHA-256 digests cover the central source files. Paths
are relative to `books/projects/milawa/ACL2` at the pinned commit.

| Source | SHA-256 |
| --- | --- |
| `levels/level8.lisp` | `d627187b79afdc187c3440aa667e021e3f67504972c7daf0ac0a4302a97a0b82` |
| `defderiv/context.lisp` | `c9550591ba1997b2d026c1f64b37363faf78860cd56bfa16a93154231722c919` |
| `defderiv/defderiv.lisp` | `90029284e66fdd3bcb8844e4d046fe584b83a4e5010f6b13a27fdc8f0794442c` |
| `build/axioms.lisp` | `346d8991d832c74e103f5746102caa410580c7d999afc9b39221424ebf4cd298` |
| `rewrite/definitions.lisp` | `c9d6557bce4af6f2526caf57a0553ff61bb0bb2ecd13437a02eb85b6f59db5f1` |
| `logic/proofp.lisp` | `2850a4ab8b65d8b6547c7d20e7bcf015d40e309184bf26b62b87e4b52972b6f6` |
| `rewrite/traces/not-compiler.lisp` | `3298d4d555c3e0726794f8013e12fcd153e07a962235d5a728f1130a846a0fa5` |
| `rewrite/traces/trace-okp.lisp` | `eba67937bbe28189af4940ed0121773131b6159ef9f0349c4ed1ef666a95e354` |
| `rewrite/traces/trace-compiler.lisp` | `26bf04e29b25a4d27c10a22b7c70c4292ee1495a49747fcd42902fe0da0e2bb7` |
| `rewrite/ccstep-check.lisp` | `4b04263f6f496d5cdb3dd102e767ced03604c82e3aef07695439399607e9e680` |

[wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level8.lisp#L254
[dispatch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level8.lisp#L42
[defs]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/definitions.lisp#L53
[appeal]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/proofp.lisp#L67
[trace]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/trace-compiler.lisp#L335
[ccstep]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccstep-check.lisp#L79
[trace-env]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/trace-okp.lisp#L71
[u-env]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/urewrite-recognizers.lisp#L164
[c-env]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-recognizers.lisp#L207
[delta-axiom]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/axioms.lisp#L50
[delta-theorem]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/not-compiler.lisp#L119
[deflist]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/utilities/deflist.lisp#L120
[utilities]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/utilities/utilities.lisp
[l7-pr]: https://github.com/hiloopai/silmaril-lean/pull/7020
[l8-guide]: https://github.com/hiloopai/silmaril-lean/blob/886b87ff4b300493dac6d5673d23facf9e745bae/docs/projects/milawa-level8.md
