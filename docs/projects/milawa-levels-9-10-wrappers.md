# Milawa Levels 9 and 10 outer wrappers

The typed entry points are `Silmaril.Logic.Milawa.Level9.Wrapper.Thms` and
`Silmaril.Logic.Milawa.Level10.Wrapper.Thms`. The source is ACL2 8.7 at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`. [Level 9 source][level9] · [Level 10 source][level10] · [Milawa notice](../../NOTICES/milawa/LICENSE.md)

## Wrapper scope

Both wrappers read the ordered extras triple `(defs worlds core)`. A typed
`EnvelopeExtras` records the successful decoding of the triple. The outer
method is `LEVEL9.PROOFP` or `LEVEL10.PROOFP`, respectively, and the ordinary
subproof list must be empty. After the static checks, the wrapper checks
the core appeal shape, compares the outer claim with the core's conclusion,
and calls the active auxiliary proof check with the same context, worlds,
definitions, and core. `proofp_iff` states the resulting typed guard at
each level. [Level 9 wrapper][wrapper9] · [Level 10 wrapper][wrapper10]

| Gate | Exact scope on the typed inputs |
| --- | --- |
| Registered axioms | The seven Level 8 formulas must occur in the ambient axiom table. |
| Registered theorems | The 42 Level 8 formulas must occur in the ambient theorem table. |
| Arity map | The typed pair spine supplies `MAPP`. The first bindings for `NOT`, `EQUAL`, `IFF`, and `IF` must be 1, 2, 2, and 3. |
| Envelope definitions | Each definition must have the source equation shape and variable scope. Its equation must pass the ambient arity lookup and occur exactly in `Context.axioms`. The wrapper uses the supplied `defs` spine. |
| Worlds | Every supplied world must pass its shape, arity and environment checks. Rules in theory buckets and `allrules` refer to ambient theorem memberships. World definitions refer to ambient axiom memberships, independently of the envelope definition list. |

The four arities and registered memberships apply to every envelope,
including one whose core uses only inherited rules. A world or definition
check may require further entries from its actual contents.
`Context.definitions` is distinct from the supplied `defs` list.
World indices and arity keys may repeat. Validation checks all worlds,
including shadowed ones. The world and arity lookups select the first
matching entry. The source adapter uses the ordered all-worlds argument
and ignores the separate initial-world argument. [Level 8 context](milawa-level8-wrapper.md) · [Shared world predicates](milawa-world.md) · [Level 9 adapter][adapter9] · [Level 10 adapter][adapter10]

The source implements the static checks using collected arities and
sorted subsets. ACL2's `logic.fast-arities-okp-removal` and
`logic.slow-formula-list-arities-correct` justify direct equation arity
checking on shaped definitions and map inputs. Sorting preserves set
membership. The ACL2 world-list arity and environment correctness lemmas
give the corresponding direct per-world predicates. The Lean wrapper
uses the shared typed `checkDefinitions` and `worldsOk` to check those
direct conditions. `staticChecks_iff` characterizes the three gates, and
`worldsOk_iff` gives per-entry facts. [Arity collection][arities] · [Sorted subset][subset] · [World arity theorem][world-arity] · [World environment theorem][world-env]

## Registration closure

| Source registration | Axioms | Theorems | Addition to the predecessor gate |
| --- | ---: | ---: | --- |
| `rw.world-urewrite-list-bldr` | 7 | 32 | None |
| `level9.step-okp` | 7 | 42 | None |
| `rw.crewrite-clause-plan-compiler` | 7 | 36 | None |
| `level10.step-okp` | 7 | 42 | None |

Level 9 registers the world urewrite builder and `level8.step-okp`.
The world builder follows `rw.urewrite-clause-bldr` to the trace-list
compiler and `clause.update-clause-iff-bldr`. Level 10 registers the
plan compiler and `level9.step-okp`. The plan compiler follows
`rw.crewrite-clause-bldr` to the clause computation and CCStep-list
builder. The registered clause computation follows `rw.crewrite-clause-aux`
to `rw.crewrite-take-step`, which adds no declared formulas. The source
image's supporting books supply the underlying builder registrations.
Reading those registrations and their transitive builder obligations gives
the two empty deltas. Each new `SourceContext` uses the predecessor's exact
predicate and has a same-context projection theorem. [Image preludes][prelude] · [Registration semantics][obligations] · [Urewrite registration][urewrite] · [Conditional rewrite registration][crewrite]

## Predecessor and local boundaries

`proofp_level8_iff` specializes the Level 9 core to the existing Level 8
checker. It projects the same core, claim, definitions, and context to
the Level 8 envelope after validating the Level 9 worlds. The reverse
direction requires those world facts and the Level 9 envelope shape.
`proofp_level9_iff` states the exact retagging equivalence when both
envelopes use the same auxiliary checker.

The one-step dispatcher reserves each new source tag for its own typed
extras. Fallback equations preserve the method, claim, ordered immediate
child conclusions, and original context with the predecessor extras.
Level 10 passes both data lists to Level 9. Level 9 passes the definitions
to Level 8. `step_inherited_derives` uses the predecessor's contract without
a soundness premise for the active level's local hook. General
`step_derives` also takes that hook's soundness proof.

| Local tag | Payload and source-visible arguments |
| --- | --- |
| `RW.WORLD-UREWRITE-LIST-BLDR` | Original and result clauses, theory name, and world index. The guard receives the ordered world list, ambient arities, claim, and child vector. Its remaining work includes first-world lookup, the fast rewrite result, and the single residual child. |
| `RW.CREWRITE-CLAUSE-PLAN-COMPILER` | World index and a parameterized plan. The hook receives the same arguments as the Level 9 hook. The source checks plan shape, recomputation and arities. If the plan is proved, the children are exactly its forced goals. Otherwise the residual claim is first, followed by the same ordered forced goals. |

The local hooks take the two source environment arguments, worlds and
arities. Their soundness contracts use the global context, per-world facts,
and same-context derivations of their ordered children. The concrete
rewrite algorithms, plan representation, and cumulative mixed-core
auxiliary traversal remain open at this interface. [World urewrite guard][guard9] · [Plan compiler guard][guard10]

The exact envelope and predecessor results are over typed appeals and
contexts. Decoded method symbols, shape of ambient tables, proper child
lists, and definitions and worlds represent their source domains.
Raw ACL2 symbol packages, malformed records, non-symbol theory keys,
and non-NIL atomic tails of list or map spines are outside the typed
representation. The source list predicates can stop at such a tail.
The core callback must supply its appropriate appeal recognizer and
auxiliary check. The wrapper proofs characterize that interface.

## Verification

```sh
lake build --wfail +Silmaril.Logic.Milawa.World.Tests \
  +Silmaril.Logic.Milawa.Level8.Wrapper.Tests +Silmaril.Logic.Milawa.Level10.Wrapper.Tests
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true \
  Silmaril/Logic/Milawa/Level10/Wrapper/Tests.lean
```

The fixtures exercise the two outer tags and predecessor projections,
deletion of every registered formula, first arity lookup, separate
definition and world failures, shadowed world validation, ordered
child and local extras forwarding, and inherited same-context
derivability. They audit the public wrapper and one-step theorems.
The inventory audit reads the source's registrations and formula forms,
including the supporting book prelude, and checks equality of membership
in both directions in Lean.

| Source file relative to `books/projects/milawa/ACL2` | SHA-256 |
| --- | --- |
| `levels/level9.lisp` | `5dd9e3a1b25318a796afc97a5a59a2946b02defd88700d26fdaf13ad18662fd0` |
| `levels/level10.lisp` | `cb5a5447db9121f6139cf661fa6055bc18622678e7b41e58d6e6f7052fab6b5a` |
| `tactics/make-image.lsp` | `129f6f6576d767979efea6a52fb54be68f3da63a6db8f239d9d55d7b35886e20` |
| `tactics/rewrite-world.lisp` | `96a5bd4125488af598b257ebe6dcac1e00dcfe31b2923ab8c99ff230332bc473` |
| `tactics/crewrite-world.lisp` | `ab18b45517f36d1b541803d65dc4e0fa3bfb4aad224893b52f1623ae31f90303` |
| `tactics/world-check.lisp` | `b8671a0b174de0b8ef689a74116daa6592703461293e161f1f17db71d21f83c5` |
| `rewrite/urewrite-clause.lisp` | `8ca7b4084066b0abe41a6b4e164290b5cfac0c470c19863221a34c43188ce3ca` |
| `rewrite/crewrite-clause.lisp` | `c66e05cce29e7e52940ae2ae0eb80b8f95309d6b8764d6589c09d7b95052cf31` |
| `rewrite/ccsteps.lisp` | `37b0448054184950d940c490d8c825509db34b9c5b45da8940d8917fdc246e18` |
| `logic/arities-okp.lisp` | `4acb178c73ee7295a0f6d49dcf5cc5a226d1a6e68bfc0132ddad04d0cb8a6fb0` |
| `utilities/mergesort.lisp` | `8374cb85e51f280ab11b19516a7a333bc63492d026acf3b8755fe30787c21a6d` |

[level9]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level9.lisp#L109-L129
[level10]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level10.lisp#L41-L58
[wrapper9]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level9.lisp#L331-L368
[wrapper10]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level10.lisp#L261-L298
[adapter9]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level9.lisp#L388-L394
[adapter10]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level10.lisp#L318-L324
[arities]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/arities-okp.lisp#L331
[subset]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/utilities/mergesort.lisp#L469
[world-arity]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/world-check.lisp#L238
[world-env]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/world-check.lisp#L580
[prelude]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/make-image.lsp
[obligations]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/context.lisp#L922-L993
[urewrite]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/urewrite-clause.lisp#L63-L65
[crewrite]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/crewrite-clause.lisp#L642-L644
[guard9]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/rewrite-world.lisp#L332-L357
[guard10]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-world.lisp#L873-L900
