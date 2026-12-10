# Milawa Levels 6–7 clause rules

The three typed Level 6 local rules derive every accepted claim in the
same `Level1.Derives` context after the source wrapper tests are met.
The typed proof and list checkers share Milawa's syntax from [#7005]
and delegate inherited tags to the concrete Level 5 step. Each
child uses the dispatcher of the active level.
Both Level 7 lifting modes terminate by kernel-checked measures and
derive equality in the same context. The Level 7 outer wrapper checks
the exact formula memberships and primitive arities, then checks every
child with the active Level 7 dispatcher. Its contract gives a checked
Level 1 witness in the original context. The source is ACL2 8.7 at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
[ACL2 8.7 Milawa source][acl2] · [Level 6 theorems](../../../Silmaril/Logic/Milawa/Level6/Thms.lean) ·
[Level 7 local theorems](../../../Silmaril/Logic/Milawa/ClauseRules/Level7/Thms.lean)

## Dispatcher and guard correspondence

| Source path | Recognition and dispatch | Staging coverage and witness status |
| --- | --- | --- |
| L6 `CLAUSE.SIMPLE-SPLIT-BLDR` | Extras are the nonempty arity-checked clause. The claim is its right-associated clause formula. The ordered children equal the formulas of `aux-split clause nil`. | `simpleSplitCheck_iff` characterizes the typed guard. `simpleSplit_derives` covers the entire unlimited frontier, including discharged branches. |
| L6 `CLAUSE.SIMPLE-LIMSPLIT-BLDR` | Extras are exactly the proper nonempty arity-checked clause and a natural limit. Both formula matches are exact. Zero is an immediate cutoff. | `simpleLimsplitCheck_iff` characterizes the typed guard. `simpleLimsplit_derives` covers all budgets, using the landed Level 4 cutoff in mixed todo/done cases. |
| L6 `CLAUSE.FACTOR-BLDR` | No children. Extras are a term and a nonempty `mapp` assignment. The term and domain keys pass the arity checks. The claim is the ordered disjunction of smart-negated bindings, OR the equality to the factored term. | `factorCheck_iff`, `factorCheck_derives` and `factorCheck_witness` cover the typed guard and every accepted term with the source context entries below. Typed pairs represent the map spine and non-NIL cdr as true. Repeated keys are legal and lookup uses the first binding. |
| L6 default | Delegate other methods to `LEVEL5.STEP-OKP`. Each of the three known methods returns its own guard's verdict. | `Level6.step` routes an unmatched tag and the original `Level5.Extras` to `Level5.step`. Same-context derivability uses `SourceContext.toLevel5` and `Level5.step_derives`. |
| L7 `CLAUSE.SPLIT-BLDR` | Extras are exactly the lift flag, natural lift limit, natural split limit and proper nonempty arity-checked clause. The claim matches the original clause. Children match the ordered clause-formula list from the **cdr** of `clause.split`. | `Level7.check_iff` characterizes the typed guard. `check_derives` and `check_witness` reconstruct cleanup, splitting and lifting in the same context. |
| L7 default | Delegate every method other than `CLAUSE.SPLIT-BLDR` to `LEVEL6.STEP-OKP`. | `Level7.step` handles the split tag and delegates unmatched tags to `Level6.step`. `step_derives` composes their same-context contracts. |
| L6 and L7 proof and list entry points | The flagged checker runs the local step and checks all ordered children. The outer `proofp` gates on inherited obligations, `mapp` and the exact arities `NOT/1`, `EQUAL/2`, `IFF/2`, `IF/3`. | `Level6.checkContext` checks six axiom and 41 theorem memberships and all four primitive arities. `checkTree` and `checkForest` validate all children. `checked_witness` obtains a checked Level 1 appeal with the same context and claim. `Level7.proofp` checks the exact Level 7 context before the auxiliary proof and list traversal. `SourceContext.toLevel6` projects the inherited requirements. `level_contract` and `checked_witness` apply to accepted Level 7 trees. |
| Inherited `CLAUSE.LIMSPLIT-CUTOFF-BLDR-NICE` | Two extras, todo and done. A proper todo and at least one nonempty list. One child with the formula of `revappend done todo`. Claim is the disjunction of the nonempty todo and done group formulas, in that order. | Level 6 invokes the landed `Level4.LimsplitCutoff.sourceOk_iff` and `derives` from [#7022]. |

[Level 6 dispatcher][l6] · [Level 7 dispatcher][l7] · [Level 7 outer wrapper][l7-wrapper] ·
[Simple split guard][simple-guard] ·
[Limited split and cutoff guards][limited-guard] · [Factor guard][factor-guard] · [Level 7 split guard][split-guard]

## Case-by-case builder correspondence

The local derivations cover every row. The Level 6 dispatch theorem
obtains its local law instances from the exact wrapper membership tests.
The Level 7 local proof uses the inherited Level 6 context and derives
the casesplit equality from the IF axioms. The Level 7 wrapper projects
those inherited facts through `SourceContext.toLevel6`.

| Upstream case | Frontier or conclusion behavior checked in Lean | Upstream reconstruction |
| --- | --- | --- |
| Simple or limited split, positive default | Move the current literal to the front of done. Empty todo returns the singleton frontier containing done. | Reassociate and permute the child clause. |
| Negative default | Recognize `NOT`, `IF(u,NIL,T)`, either orientation of `EQUAL` with NIL, and either orientation of `IFF` with NIL. Move canonical `NOT u` to done. | Use the exact standardization equality and substitute into the negative equality literal. |
| Double negative | Replace the head by the inner guts before trying to split an IF. Preserve the remaining budget. | Compose the two complementary-literal laws. |
| Positive IF `(if a b c)` | Left todo starts with `NOT a,b`. Right todo starts with `a,c`. | Combine the two clause proofs on the test. |
| Negative IF `(not (if a b c))` and its other negative spellings | Left starts with `NOT a,NOT b`. Right starts with `a,NOT c`. | Combine the negative clauses and restore the original spelling. |
| Both branches trivial | Produce no residuals. Triviality uses an obvious introduced literal, a complement between the pair, or a complement in rest or done. | Build both closed branch proofs. |
| Left or right only trivial | Recurse into the surviving branch with the original limit. | Rebuild the discharged branch and combine it with the surviving proof. |
| Neither branch trivial | Recurse into both branches. Decrement a finite positive split limit and combine `left.reverse ++ right`. | Recover the two ordered slices of proofs before combining branches. |
| Limited cutoff | Zero takes precedence over empty todo and returns `[done.reverse ++ todo]`. | Call the landed cutoff guard and derivability theorem. |
| Factor, bound true or false | Factor the IF test first. Lookup in the original ordered assignment and factor the selected arm. | Use the matching binding and the term equality for the selected arm. |
| Factor, missing binding | Rebuild IF from the factored test and both factored arms. | Apply IF congruence under the assignment. |
| Factor, other call or lambda | Recurse through ordered call arguments and lambda actuals. Preserve lambda formals and body. Variables and quoted constants are fixed. | Use function or lambda congruence, or reflexivity. |
| L7 lift disabled or already lifted | Use the original clause when disabled. A lifted term is fixed. Enabled lifting returns its projected clause in reverse input order. | Reuse the split proof in the disabled case. |
| L7 unlimited lift | A zero lift limit selects unlimited passes. For a non-IF with nested IFs, collect simple tests in source preorder, including repeats and tests in lambda actuals. | Case split on the selected tests and factor both arms. Collapse equal arm terms. |
| L7 bounded lift | Select a prefix of tests, spending the budget left-to-right through an outer IF's test, true arm and false arm. Each literal receives a fresh lift budget. Iterate until lifted or the source budget is zero. | Produce the literal equalities, restore the original literals and reverse the resulting disjunction. |
| L7 split | Zero selects the unlimited splitter. Positive values use the limited splitter with the cutoff ordering above. | Supply restored clause proofs to the corresponding split builder. |
| L7 cleanup, normalize | Standardize the six negative shapes and repeatedly cancel leading pairs. | Rewrite each affected literal under IFF. |
| L7 cleanup, obvious or complementary | Remove a clause if it has an obvious literal or a complementary pair. | Prove the removed clause and reinsert it in order. |
| L7 cleanup, absurdity | Delete absurd literals. If any remaining clause becomes empty, restore the **entire raw frontier**. | Weaken retained proofs where literals were dropped. Reuse the original ordered proofs on rollback. |
| L7 cleanup, duplicates and supersets | Keep the last occurrence of a literal. Drop a candidate with a subset among the pending or already-kept clauses. Return survivors in their original order. | Weaken a surviving subset to each removed clause. |

[Unlimited split][aux] · [Limited split][lim] · [Literal spellings][basic] ·
[Factor traversal][factor] · [Lifting][lift] · [Bounded lifting][limlift] ·
[Simple test order][tests] · [Case split][cases] · [Cleanup][clean] · [Supersets][supersets]

## Prior draft boundary

- [#6495] generated native witnesses for the ordinary and negative default
  split arms. Conditional and double-negative arms, limited splitting, factor
  and the cutoff were excluded in that native slice.
- [#6568] added Lean recognition for limited splitting and factor, then
  checked externally generated predecessor recipes. Recipe input slots had to
  match the original ordered premise conclusions.
- [#6604] retained the Level 6 fallback and generated a native Level 7 witness
  for the scalar/no-lift, zero-split-limit case with an obvious quoted literal
  and no residuals.
- [#6722] computed broader Level 7 frontiers in Lean for disabled lifting and
  positive lift limits through ten, with ordered predecessor recipes supplied
  externally. Unbounded lifting and larger lift limits were excluded there.
  [#6740] checked such predecessor recipes in blocks, preserving exact
  contextual derivations across block boundaries. Block checking validates
  the supplied witnesses. The source recipe generator supplies those witnesses.
- [#7005] supplies the shared typed API. [#7019], merged at `aae7e92d12`,
  supplies Level 2 recipes with the same proof context. The factor theorem composes at the
  `Level1.Derives` boundary. `factorCheck_witness` obtains a checked
  appeal from that derivation. [#7047] isolates the local factor rule
  and shared builders on main at `747f1c31d1c8`. This draft uses those
  landed definitions. The landed [#7034] exports Level 3's same-context
  `step_derives`. [#7079] exports the corresponding concrete Level 5
  step and proof, including its attachment to the landed Level 4 API.
  The Level 5 merge is `5e9279b0f0`.
  Level 6 calls that one-step checker and keeps its own tree recursion.

## Contextual proof and shared cutoff dependencies

`factorCheck` computes method and extras shape, term and key arities, the
absence of children and syntactic equality of the claim. `FactorBasis`
names the exact three source axioms and two admitted source theorems
used by the proof. With source variables `X`, `Y` and `Z`, the formulas
are as follows.

| Context list | Entry |
| --- | --- |
| `axioms` | `X = X` |
| `axioms` | `X ≠ NIL ∨ IF(X,Y,Z) = Z` |
| `axioms` | `X = NIL ∨ IF(X,Y,Z) = Y` |
| `theorems` | `X ≠ Y ∨ Y = X` |
| `theorems` | `X ≠ Y ∨ Y ≠ Z ∨ X = Z` |

The factor proof uses exact membership, Level 1 instantiation,
functional equality for named calls, and congruence for lambdas.
Lambda congruence derives equality of the two instantiated bodies,
then uses the two beta steps and equality symmetry and transitivity.
Both factor traversals are structural. Both splitters use a
kernel-checked decreasing work-list weight. The full wrapper uses
the exact source formula lists in `Level6.Context.Defs`. The kernel
proof connects that wrapper guard to `SourceContext`, then obtains
the factor basis from those tables.
[Context definition](../../../Silmaril/Logic/Milawa/Level6/Context/Defs.lean) ·
[Source axioms][axioms] · [Source equality builders][pequal]

The splitter reconstructs each recursive frontier in the same context.
For positive and negated IF it instantiates the pinned auxiliary
theorems. It builds trivial arms using the negative-literal laws,
quoted-constant evaluation and contextual disjunction weakening.
The mixed limited case checks and invokes
`Level4.LimsplitCutoff.sourceOk_iff` and `Level4.LimsplitCutoff.derives`,
then regroups the result for the recursive invariant. The shared
interfaces at that boundary are `Builders.literal`,
`Disjunction.ofList_formula`, `Disjunction.ofList_leaves` and
`Disjunction.deriveOfSameLeaves`. `Level1.derives_witness` converts
the resulting derivation to checked appeal existence.
[Auxiliary split laws][aux-support] · [Landed cutoff][#7022]

## Lifting termination

`liftUnlimited` recurses on `unliftedRank`. The rank takes maximum
conditional depth below a non-IF head, and the maximum of the three
child ranks at an outer IF. Factoring under a map that covers every
simple test drops positive conditional depth. Case splitting inserts
only simple test heads, so its branches have strictly smaller
unlifted rank when lifting can continue. This avoids a traversal cap
and proves that the unbounded result is lifted.

`liftLimited` threads the original source budget through tests and
arms. A nonfinal pass with a positive budget consumes at least one
test. It terminates on the remaining budget and preserves the source
zero and exhausted-budget behavior. `liftTerm_derives` composes the
equality from each pass. The casesplit proof checks the factor law for
each leaf assignment, contracts equal branches and uses checked IF
congruence under outer conditionals.

`check_derives` obtains the raw frontier proofs from the cleaned
frontier. It reconstructs obvious and complementary clauses, uses
a surviving subset for each removed clause, and restores normalized
literals. The Level 6 splitter consumes those proofs. With lifting
enabled, a checked implication restores each original literal and
a final permutation restores the source's input order.

## Level 7 outer context and recursion

The source declares `@obligations level7.step-okp` from
`clause.split-bldr` and `level6.step-okp`. The pinned
`defobligations` and `defderiv` registrations give the split builder
five axiom and 20 theorem references. Each occurs among the inherited
six axioms and 41 theorems. `Source.splitAxiomGates_subset` and
`Source.splitTheoremGates_subset` kernel-check the two inclusions
using the formula bodies. The specification gives the union of both
branches, and the executable gate checks the inherited tables once.
`checkContext_iff` connects that Boolean check to the union and
`SourceContext.toLevel6` projects it. A typed list of arity pairs
supplies the map shape and retains the source's first binding lookup.
[Level 7 obligations][l7] · [Obligation registration][obligations] ·
[Derived builder registration][defderiv] · [Level 7 context](../../../Silmaril/Logic/Milawa/ClauseRules/Level7/Context/Thms.lean)

`checkTree` and `checkForest` are the proof and list arms of the
same recursion. A parent's local step inspects its ordered child
claims. Every child is then checked with the Level 7 dispatcher,
including children of an inherited parent. `proofp` applies the
context gate before recursion. `accepts_iff` relates that executable
check to the context predicate, tree result and exact returned
claim. The auxiliary tree and forest derivation theorems take the
context predicate explicitly. `checked_witness` gives existence
of a checked Level 1 appeal in the supplied context.
[Auxiliary source recursion][l7-aux] · [Typed wrapper and proof contract](../../../Silmaril/Logic/Milawa/ClauseRules/Level7/Thms.lean)

## Concrete inherited API

`Level6.Extras.inherited` carries `Level5.Extras`.
`Level7.StepExtras.inherited` carries `Level6.Extras`. The
`step_inherited` theorems preserve the context, method, claim,
ordered child conclusions and those extras. Both proof trees check
every child at the active level. They require the concrete context
gate only at the outer entry.

`Level6.checkContext_iff_level5` states that the Level 6 gate is the
exact Level 5 gate plus the theorem membership
`IFF(NOT(NOT(X)),X) = T`. The axiom tables have the same
memberships. `Level6.SourceContext.toLevel5` and
`Level7.SourceContext.toLevel5` project the inherited facts in the same
caller context. The two public `level_contract`, `checked_witness`
and `check_sound` theorems use the concrete dispatch contracts.

For the [Level 8 wrapper][#7082], use concrete `Level7.Appeal` and
`Level7.StepExtras` and call `Level7.checkTree ctx core` or
`Level7.step ctx method claim children extras`. The one-step proof is
`Level7.step_derives ready accepted proved`, with
`ready : Level6.SourceContext ctx` obtained by applying
`Level7.SourceContext.toLevel6` to the projected Level 7 context.
`Level7.level` has type `Level Level7.Appeal`. The three declarations
`level_contract`, `checked_witness`, and `check_sound` now compose
directly with the inherited contracts.

## Verification and remaining integration

```sh
lake build --wfail \
  +Silmaril.Logic.Milawa.Level1.Tests +Silmaril.Logic.Milawa.Level2.Tests \
  +Silmaril.Logic.Milawa.Level3.Tests +Silmaril.Logic.Milawa.Level4.LimsplitCutoff.Tests \
  +Silmaril.Logic.Milawa.ClauseRules.Factor.Tests +Silmaril.Logic.Milawa.Level6.Tests \
  +Silmaril.Logic.Milawa.Level5.Tests +Silmaril.Logic.Milawa.ClauseRules.Tests \
  +Silmaril.Logic.Milawa.ClauseRules.Level7.Tests +Silmaril.Logic.Milawa.ClauseRules.Level7.MixedTests
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/ClauseRules/Level7/Tests.lean
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.Level6.Tests +Silmaril.Logic.Milawa.ClauseRules.Level7.Tests +Silmaril.Logic.Milawa.ClauseRules.Level7.MixedTests'
```

The outer-wrapper fixtures remove each formula gate, shadow each
primitive arity, reject malformed extras and reorder premise claims.
The mixed fixtures cover Levels 1–6 and 1–7. They exercise a concrete
Level 3 subset payload, Level 4 cutoff and rewrite trace payloads,
and Level 5 equality-trace data. A Level 6 split recurs below a
Level 4 node and a Level 7 split recurs below a Level 1 node.
Rejections cover malformed cutoff and equality-trace extras,
missing context entries, and ordered child mismatches.

The correspondence begins at typed appeals and contexts. Raw ACL2
decoding and exact malformed-input correspondence remain open.
The executable checker uses Boolean context, step and tree tests.
Witness existence is a separate theorem in `Prop`. Computable
general witness generation remains open.

## Source digests

These SHA-256 values are for the original Lisp text bytes, with paths relative
to `books/projects/milawa/ACL2` at the pinned ACL2 commit.

| Source | SHA-256 |
| --- | --- |
| `levels/level6.lisp` | `ae5699551972d48b92fa47176ec5b0bcc35b3858d8dff473a80ffa97ec913250` |
| `levels/level7.lisp` | `540284f2856a602b5fc65c5e7bd9b8b23d4247eb5690f7cc10fb633c27d84068` |
| `clauses/aux-split.lisp` | `7e19ab5b8b525498db023fdd0dea5a262c51a0396ea882b7f721b83e0be2eeb0` |
| `clauses/aux-split-bldr.lisp` | `487690cebc6c2a261d2661671f32407b27b2b192c02bc566d76db8f31deb8d5a` |
| `clauses/aux-split-support.lisp` | `8ed56d0c0b7c4560910d3000af39b1d92e6d582ae44593f476d3ce48a68980a7` |
| `clauses/aux-limsplit.lisp` | `277cc96c8023392567be8d2fe40c80f63d7afc95db6d68cf871244e5b09613f4` |
| `clauses/aux-limsplit-bldr.lisp` | `978d8fa6326d076ca0b6e8c8f70b4c1d599126f9bee2bb89c727f7672e769649` |
| `clauses/if-lifting/factor.lisp` | `e78363ddd26305fdf72ee8ee00ab0d5d3377bee29511ca022c5318a096884156` |
| `clauses/if-lifting/factor-bldr.lisp` | `7d6df439778aaa499e4ac17205713d14827cd9811c72202ce4aaf3d2fedbc878` |
| `clauses/if-lifting/lift.lisp` | `466a8411be023dbc8440b60f55c9798acd6a3c0a4baa21d16d9f90885f18a89d` |
| `clauses/if-lifting/unlifted-subterms.lisp` | `f5139382c3e48c5de2c713c32d2ad8aca905e4f061b7ed126ab3c166f5c36683` |
| `clauses/if-lifting/limlift.lisp` | `910a768f77f51ba3ebd535917caa3fc94ba522619421f56e5e417b4551290052` |
| `clauses/if-lifting/term-tests.lisp` | `1056b28a0b3edc208d4841f69f306c42f673a8e9b11c13d0e88e8e07c800edee` |
| `clauses/split.lisp` | `8627c36719bf2e5eb8b2b369d5740c0e89877b7ea1a502cdb283ffff322f1ff5` |
| `clauses/split-bldr.lisp` | `59bf6af811f3c402248271dbd432005566248bc9ef5336996ea72d4c58c6ae8d` |
| `clauses/clean-clauses.lisp` | `b271c85672bf76529316e07b457a62b26ddce99e054cd53d6cfae369d5c237b1` |
| `build/axioms.lisp` | `346d8991d832c74e103f5746102caa410580c7d999afc9b39221424ebf4cd298` |
| `build/pequal.lisp` | `20a421d59cfc8e6ce18adb5e0ae0e6fa1acf4603cd8a2fc45eeb8af1384dcbc2` |
| `build/prop.lisp` | `5a703171d86298ca3d30129d4c9c13fcfcb1b30e4818738d3b7b6e147513cbd4` |
| `build/lambda.lisp` | `a2bb04ac6b5998c18ca61ca176cb2b1b70cb57828813bd36aee96c05ca86cb6e` |
| `utilities/utilities.lisp` | `725b7c853fa333b3e9696a09d6cf003e96c1d8aef1abe352077379ac47f1e3cb` |
| `clauses/if-lifting/casesplit.lisp` | `319d8261de377a88cd51c4408a45b734e5cebde778b9b39e48d9f776701105db` |
| `clauses/if-lifting/casesplit-bldr.lisp` | `b63dc1632b768e74cf7d53ae207fd7b1a1ea263c431a61399595408857b38cd8` |
| `clauses/if-lifting/lift-bldr.lisp` | `35525abbfdf4148fc4b54c70ffdca3a4af9517637e2918fbbd5292a411d91fa7` |
| `clauses/if-lifting/limlift-bldr.lisp` | `f1fd70779a05c0115b5abe0971578dfea4418830a82e780e781d9a165f645f88` |
| `clauses/update-clause-bldr.lisp` | `7bb1cb15d636d90cb3236ab5cdc16d27eaaebfb100101dc7635cf6aa5fee4bbe` |
| `clauses/update-clause-iff-bldr.lisp` | `7873ef40f17baedf7d568f7934062ea14cded8568621112bfcbc7ec1d90f70e4` |
| `utilities/extended-subsets.lisp` | `163107eb8d6b0ecffe7890b196fc4bb597e62055b815b06f77a751111543ebfa` |
| `utilities/fast-remove-supersets.lisp` | `75d3047a80e2d2f9fa2ac4613051aa16d66acb264311f344ed831238c0e78f47` |
| `defderiv/context.lisp` | `c9550591ba1997b2d026c1f64b37363faf78860cd56bfa16a93154231722c919` |
| `defderiv/defderiv.lisp` | `90029284e66fdd3bcb8844e4d046fe584b83a4e5010f6b13a27fdc8f0794442c` |

[acl2]: https://github.com/acl2/acl2/tree/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2
[l6]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level6.lisp#L42
[l7]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level7.lisp#L42
[simple-guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-split-bldr.lisp#L296
[limited-guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-limsplit-bldr.lisp#L616
[factor-guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/if-lifting/factor-bldr.lisp#L545
[split-guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/split-bldr.lisp#L250
[aux]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-split.lisp#L351
[lim]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-limsplit.lisp#L41
[basic]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/basic.lisp#L108
[factor]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/if-lifting/factor.lisp#L41
[lift]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/if-lifting/lift.lisp#L48
[limlift]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/if-lifting/limlift.lisp#L91
[tests]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/if-lifting/term-tests.lisp#L319
[cases]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/if-lifting/casesplit.lisp#L43
[clean]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/clean-clauses.lisp#L1280
[supersets]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/utilities/extended-subsets.lisp#L331
[#6495]: https://github.com/hiloopai/silmaril-lean/pull/6495
[#6568]: https://github.com/hiloopai/silmaril-lean/pull/6568
[#6604]: https://github.com/hiloopai/silmaril-lean/pull/6604
[#6722]: https://github.com/hiloopai/silmaril-lean/pull/6722
[#6740]: https://github.com/hiloopai/silmaril-lean/pull/6740
[#7005]: https://github.com/hiloopai/silmaril-lean/pull/7005
[#7019]: https://github.com/hiloopai/silmaril-lean/pull/7019
[axioms]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/axioms.lisp#L41
[pequal]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/pequal.lisp#L52
[#7022]: https://github.com/hiloopai/silmaril-lean/pull/7022
[#7034]: https://github.com/hiloopai/silmaril-lean/pull/7034
[#7047]: https://github.com/hiloopai/silmaril-lean/pull/7047
[#7079]: https://github.com/hiloopai/silmaril-lean/pull/7079
[#7082]: https://github.com/hiloopai/silmaril-lean/pull/7082
[aux-support]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-split-support.lisp#L94
[l7-wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level7.lisp#L236
[l7-aux]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level7.lisp#L97
[obligations]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/context.lisp#L971
[defderiv]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/defderiv.lisp#L890
