# Milawa Level 5

Import `Silmaril.Logic.Milawa.Level5.Thms` for the typed dispatcher, its
context check, and the same-context derivability and soundness theorems.

## Dispatcher additions

ACL2 8.7 pins the source to `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
The 25 entries in `Level5.dispatcher` follow `level5.step-okp` in source
order. The last source branch delegates to `level4.step-okp`.
[Dispatcher][dispatcher] · [Proof recursion and wrapper][wrapper]

| Branches | Typed guard |
| --- | --- |
| Two equality-trace methods | Extras pair a trace with a hypothesis box. Both check the box arities, the recursive trace recognizer, the exact claim, and empty appeal children. The contradiction branch additionally checks trace arities and the contradiction shape. |
| Three clause updates | NIL extras, a clause premise, and a nonempty ordered list of update premises. The clause premise is reconstructed from the right operands and the claim from the left operands. The IFF rows have conclusion `IFF(a,b) = 'T`. The disjoined method requires the same left disjunct throughout. |
| Two lambda rules | The formals must be proper, unique variables, with one ordered equality premise per formal. Both lambda applications use the supplied body, which must be closed over the formals and pass its arity check. The disjoined variant also checks the shared left disjunct against the arity table. Zero formals and zero premises are admitted. |
| Two negative splits | NIL extras and three ordered premises in the generated `defderiv` shapes. The two cases differ in the exact nesting of the suffix disjunctions. |
| Sixteen conditional rules | NIL extras and exact ordered equalities or disjunctions, with separate EQUAL and IFF conclusions and shared-disjunct forms. The NIL and true-branch cases arity-check the otherwise unused branch term. The combined and same-target cases have no supplied-term arity check. |

The two equality-trace methods share all eight trace methods. The recognizer
uses strict source term order, preserves the exact left/right box grouping,
and checks all children. A leaf must match the trace reconstructed from a
box member. The three transitivity branches and weakening use the child
cons spine, so a non-NIL tail atom is allowed there. The typed trace
records whether that atom is NIL for the exact leaf comparison. The
contradiction cases are distinct quoted constants under EQUAL, NIL and T
under IFF, and a term paired with any of the source negative forms.
[Trace shape][trace] · [Trace recognizer][trace-ok] · [Contradiction cases][contradictions]

## Wrapper and derivability

`checkContext` checks six exact axiom memberships, 40 exact theorem
memberships, and the first bindings for `NOT/1`, `EQUAL/2`, `IFF/2`, and
`IF/3`. Pair entries in the typed arity cons spine satisfy source `mapp`
by construction. Repeated keys retain first-binding lookup. The Level 5
wrapper carries forward the Level 4 axiom set and 29 theorem memberships.
Its 11 new theorem memberships are the eight IF schemas, the IFF NIL/T
contradiction, and the two NOT contradiction facts. The code records
each concrete formula and its source name. `checkContext_iff` proves the
Boolean test equivalent to `SourceContext`. `SourceContext.toLevel4`
projects the predecessor's facts in the supplied context.
`checkContext_iff_level4` characterizes the full check as the Level 4 check
and the memberships in `Source.addedTheorems`.
[Wrapper][wrapper] · [Obligation expansion][obligations]

`localOk` runs the source guards. `local_derives` proves that any admitted
local step with Level 1 derivations of the children derives its exact
claim in the same context. The proofs use ordered disjunctions, the
source theory memberships, and Level 1 inference. Lambda congruence
recurses over the body, including nested applied lambdas, and uses
beta reduction in the same context. The equality-trace proof lifts the
selected hypothesis into the source box formula, then handles mixed
EQUAL/IFF transitivity, weakening, and contradiction.

`Level5.level` checks the wrapper once and uses the Level 5 dispatcher
for every node. A fallback node calls the public `Level4.step` with the
original context, method, claim, ordered immediate conclusions, and
`Level4.Extras`. The two fallback equations cover direct NIL and the
unchanged inherited payload. `Level5.step_derives` uses the projected
wrapper facts and `Level4.step_derives` to derive inherited claims from
the recursively checked children. `level_contract` proves Level 1
derivability, `checked_witness` gives a checked Level 1 appeal in the same
context, and `check_sound` applies the contract to a compatible model
of that context.

The predecessor dependency is the public Level 4 typed checker, which
dispatches the 34 active local arms and delegates lower methods to Level 3.
The correspondence starts with typed appeals and the pinned recognizer
definitions. Raw Lisp decoding and historical execution are outside this
interface. [Level 4 checker](milawa-level4.md)

## Verification

```sh
lake build --wfail +Silmaril.Logic.Milawa.Level4.Tests +Silmaril.Logic.Milawa.Level4.RewriteTrace.Tests +Silmaril.Logic.Milawa.Level5.Tests
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level5/Tests.lean
```

The fixtures cover each Level 5 dispatcher tag and trace method. The mixed
tree passes a Level 3 subset payload and a Level 4 cutoff payload through
the fallback, with Level 5 methods at the root and below the cutoff.
Changing the cutoff spine or the Level 5 descendant causes rejection.
Other fixtures check the inherited rewrite trace payload and its live
theorem membership, and show that removing a newly required theorem
can leave the Level 4 wrapper satisfied. The tests print the kernel axiom
dependencies of the public contracts.

## Pinned sources

The paths below are relative to `books/projects/milawa/ACL2`. They include
the dispatcher, local recognizers, ordering functions, and context
formula definitions. [Milawa license and attribution][license]

| Path | SHA-256 |
| --- | --- |
| [`levels/level5.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level5.lisp) | `0540f5cf5393c81c3a93b6e80717a01c83e73d174068a234202c6188966514ff` |
| [`levels/level4.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level4.lisp) | `09ccceeeb997eab7bbcacce0607d0e93664ca838a8a82cac9ad5a0f79f1d124b` |
| [`defderiv/context.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/context.lisp) | `c9550591ba1997b2d026c1f64b37363faf78860cd56bfa16a93154231722c919` |
| [`defderiv/defderiv.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/defderiv.lisp) | `90029284e66fdd3bcb8844e4d046fe584b83a4e5010f6b13a27fdc8f0794442c` |
| [`clauses/aux-split-support.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-split-support.lisp) | `8ed56d0c0b7c4560910d3000af39b1d92e6d582ae44593f476d3ce48a68980a7` |
| [`clauses/basic.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/basic.lisp) | `48de9d928a56ba646ab05b0e314c4ea88d2dc2dbfa9744bb95e13588259e172b` |
| [`clauses/basic-bldrs.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/basic-bldrs.lisp) | `9924f186deb762a3c1eff3560bc458d715660446a25594f0bbb312f38797fffd` |
| [`clauses/disjoined-update-clause-bldr.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/disjoined-update-clause-bldr.lisp) | `2e9067332d215107dafdfb1abb4065be0801bdd0cb3b7f0f2b95c7664c981de5` |
| [`clauses/update-clause-bldr.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/update-clause-bldr.lisp) | `7bb1cb15d636d90cb3236ab5cdc16d27eaaebfb100101dc7635cf6aa5fee4bbe` |
| [`clauses/update-clause-iff-bldr.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/update-clause-iff-bldr.lisp) | `7873ef40f17baedf7d568f7934062ea14cded8568621112bfcbc7ec1d90f70e4` |
| [`clauses/if-lifting/casesplit-bldr.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/if-lifting/casesplit-bldr.lisp) | `b63dc1632b768e74cf7d53ae207fd7b1a1ea263c431a61399595408857b38cd8` |
| [`build/axioms.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/axioms.lisp) | `346d8991d832c74e103f5746102caa410580c7d999afc9b39221424ebf4cd298` |
| [`build/equal.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/equal.lisp) | `8009982121032834be228294e6b21e6022b24dbe7a7445aa1310799dd422aee1` |
| [`build/if.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/if.lisp) | `950bdf9cfe11a367cba9240f3245f2f2838d51e5f99c3208a88cba0b43b5779f` |
| [`build/iff.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/iff.lisp) | `53f9f2fb744ec904b9c59c51a28181646025cf59602aba0b8a5514827bc307c2` |
| [`build/lambda.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/lambda.lisp) | `a2bb04ac6b5998c18ca61ca176cb2b1b70cb57828813bd36aee96c05ca86cb6e` |
| [`build/not.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/not.lisp) | `d14b17aea15aab366b76f7aa5a490a068d8cac77909e48b4626e471e324d300e` |
| [`build/pequal.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/pequal.lisp) | `20a421d59cfc8e6ce18adb5e0ae0e6fa1acf4603cd8a2fc45eeb8af1384dcbc2` |
| [`logic/term-order.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/term-order.lisp) | `6cd17ed33bc222a97aa4a1162cb2c4c7c807d3ac2f29c224672ebd23681fded8` |
| [`utilities/total-order.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/utilities/total-order.lisp) | `0fe9ec617522e460cd29c4f54a95e85d9ff3f7afe45156dfb9f0e601cfb0d113` |
| [`utilities/utilities.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/utilities/utilities.lisp) | `725b7c853fa333b3e9696a09d6cf003e96c1d8aef1abe352077379ac47f1e3cb` |
| [`rewrite/assms/contradiction-bldr.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/contradiction-bldr.lisp) | `1bd901610a3af6fc1678c3b43b088e1182855facc58f721c1a215a1980e1bfbe` |
| [`rewrite/assms/contradictionp.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/contradictionp.lisp) | `c837998865173871db64612fc90b9eb6039f2b1b632bb88958ed1675565ba041` |
| [`rewrite/assms/direct-iff-eqtrace.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/direct-iff-eqtrace.lisp) | `4f447b9514bd561c0e259fd19282f4595ea75130e2273ae0283e894913b71d26` |
| [`rewrite/assms/eqtrace-compiler.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/eqtrace-compiler.lisp) | `bd1c54256c08a20939b9de2752b349811ca1f28838133e276f6b59c75d1868f3` |
| [`rewrite/assms/eqtrace-okp.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/eqtrace-okp.lisp) | `39a0e8386b952be241238ffe504d9c1192ea0ec63462784f12a31ee052724aae` |
| [`rewrite/assms/eqtracep.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/eqtracep.lisp) | `0f8cc12b1267d0e5b1d2259e8bcba0b556424a1d0c855561ba4a8a004f2c29a4` |
| [`rewrite/assms/hypboxp.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/hypboxp.lisp) | `8ae7fdad0dab25e86a1b7c9988d06e084b2fc341d9863a0c408a137ee30a9fd2` |
| [`rewrite/assms/hypbox-arities.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/hypbox-arities.lisp) | `137248c9b539e3f4c6d7c18f069e92fb28665cd53273927c887db0a00ef05a6b` |
| [`rewrite/assms/negative-iff-eqtrace.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/negative-iff-eqtrace.lisp) | `f53aa600b62edb0bc1ed6550838146a6aa138c184e24c6a2dc715546e6982836` |
| [`rewrite/assms/primary-eqtrace.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/primary-eqtrace.lisp) | `33f572020829a7391b3db193972ca7d8ee46a7cebaa98f43a85af98abe72ab4d` |
| [`rewrite/assms/secondary-eqtrace.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/secondary-eqtrace.lisp) | `27153e8de61c8c3d72c0d268498b98c2de7846cfccf1b6c48ad8ddba349504fc` |
| [`rewrite/assms/transitivity-eqtraces.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/transitivity-eqtraces.lisp) | `cf4fc781d9628b8a1d3db29b2b0fc430fe27b61d4e48c3b77aa1b62f21d87a6d` |
| [`rewrite/assms/weakening-eqtrace.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/weakening-eqtrace.lisp) | `b6e288f7ba01845838651087b4dae984cf0053bcde50838063224fe2aa48d276` |
| [`rewrite/traces/basic-if-lemmas.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/basic-if-lemmas.lisp) | `6e8ae2a3e1a0a0b6fd43aef3a545ffb8b3082f0d7538f56199b90b09c0643de2` |
| [`rewrite/traces/crewrite-if-lemmas.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-if-lemmas.lisp) | `cfe2e7296199f54b146cde7ee043b705d6c24936961e210febdd77fe2df90148` |
| [`rewrite/traces/crewrite-if-lemmas2.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-if-lemmas2.lisp) | `45548ba4cc830e1925fd446d66194c2894f12da7319f58d69f30d18c62e6362f` |
| [`rewrite/traces/crewrite-rule-compiler.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-rule-compiler.lisp) | `6aea7da0fc0a5c2109bbc9df26e2e669e567d3d8cf83e63d64d68b02452622ef` |
| [`rewrite/traces/if-lemmas.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/if-lemmas.lisp) | `b327520c749df541daf55919db359db5dac666336967b586c3eb6d11be162137` |
| [`rewrite/traces/urewrite-if-lemmas.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/urewrite-if-lemmas.lisp) | `59efec67c96528c9da48703f153c39ff27af380cd04cdc0bd61eaeda71ec27ef` |

[dispatcher]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level5.lisp#L40-L72
[wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level5.lisp#L277-L298
[trace]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/eqtracep.lisp#L56-L100
[trace-ok]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/eqtrace-okp.lisp#L47-L111
[contradictions]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/contradictionp.lisp#L41-L69
[obligations]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/context.lisp#L922-L1000
[license]: ../../../NOTICES/milawa/LICENSE.md
