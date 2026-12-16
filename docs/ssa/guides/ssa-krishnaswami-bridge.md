# Neel Krishnaswami’s calculi and Silmaril’s SSA languages

**Neel Krishnaswami** wrote the intrinsic
calculi and their metatheory in
`ssa-v2` at `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [source notice](../../../NOTICES/KrishnaswamiSSA/README.md) for attribution
and permission. Links to the port follow the source paths. For example,
`Iter/Syntax/Thms.lean` corresponds to `lean/SSA/Iter/Syntax.lean` at that
revision. The translations, correspondence proofs and examples here
are new Silmaril work. They leave the source judgments unchanged and reuse
[Isotope](../../../Silmaril/SSA/Isotope/Thms.lean) for native syntax, typing,
semantics and compilation.

Import [`Silmaril.Calculi.SSABridge.Thms`](../../../Silmaril/Calculi/SSABridge/Thms.lean).
Names below are relative to `Silmaril.Calculi.SSABridge`. The source namespace
is `SSA`, and the native languages live in `Silmaril.Isotope`.

## Syntax and substitution

The input is [`SSA.Tm S ε Γ A`](../../../Silmaril/SSA/Krishnaswami/Iter/Syntax/Thms.lean).
[`toIter`](../../../Silmaril/Calculi/SSABridge/Defs.lean) sends it to
`LetIter.LocallyNameless.Tm Empty (Op S) Γ.length`. The input variables
remain in scope even though there are no free *names*.

| Source | Native representation |
| --- | --- |
| Base, unit, product, zero, sum | `typeCode` and its inverse `sourceType` |
| Head of the context list | Last slot of `context Γ`, at index zero |
| `pop p`, `eop f` | Distinct opcodes `Op.pure p`, `Op.imp f` with translated endpoints and effects `false`, `true` |
| `let_`, `letpair` | `let₁`, `let₂`, with the second component at zero and the first at one |
| `iter` | Initialize once, return on the left, feed back on the right |
| `Tm.up` | Erase subsumption without changing the code |
| `Ren`, `Subst` | Tabulate `renMap`, `substitution` over every finite slot |

[`derivation`, `toIter_ren`, `toIter_subst`, `substitution_typed`](../../../Silmaril/Calculi/SSABridge/Syntax/Thms.lean)
give exact typing data and literal commutation with native capture-avoiding
operations. [`toIter_image` and `toIter_image_pure`](../../../Silmaril/Calculi/SSABridge/Image/Thms.lean)
characterize the two images by exact positional typing and, for the lower
effect, native syntactic purity. Reconstruction is existential. Internal
type annotations can disappear, so raw code does not determine a unique
intrinsic term.

## Fragments and control flow

- [`toCase_image`, `toCase_subst`, `case_representable`, `seq_representable`](../../../Silmaril/Calculi/SSABridge/Fragments/Thms.lean)
  cover the pure LetCase grammar and both loop-free inclusions, including
  effectful instructions at the upper effect.
- `toParIter` uses the sequential inclusion. `recover_toParIter` recognizes
  its image, `toParIter_subst` transports substitution, and
  `toParIter_denote` preserves the monadic denotation for every parallel
  pairing. `parallel_pair` identifies parallel and sequential pairing
  for pure operands. This λ_iter translation is sequential. For concurrent
  effects, use the parallel region compiler below.
- [`toRegion`](../../../Silmaril/Calculi/SSABridge/Regions/Defs.lean) compiles
  through the native CPS compiler, with the result at exit zero.
  [`toRegion_eval_iff`, `toRegion_fault_iff`, `toRegion_diverges_iff`](../../../Silmaril/Calculi/SSABridge/Regions/Thms.lean)
  compare native executions in agreeing positional environments. Primitive
  returns, faults and divergence are arbitrary relations on values and states.
  `toRegion_obs_iff` preserves and reflects equality of these observations.
- `region_representable` covers all exactly typed single-exit regions here.
  `exits_representable` handles any finite ordered exit family, including
  none, using the native sum encoding and decoder. The reverse comparison
  is observational. It does not recover the original graph literally.

## Source equations and models

[The native image of `SSA.Eqv`](../../../Silmaril/Calculi/SSABridge/Equations/Thms.lean)
uses the existing `AbortEquiv` extension. Neel’s
[`abort_bind`](../../../Silmaril/SSA/Krishnaswami/Iter/Eqv/Thms.lean)
sequences elimination of an effectful term of empty type. `toIter_eqv`
translates every derivation, including the uniformity square in the extended
theory. `sequenceAborts_eqv` gives base-theory equality after sequencing
aborts on both sides. `toIter_denote_eq` gives denotational equality for
lawful set-valued Elgot monads with decidable base-type equality and an
interpretation respecting primitive purity. The bridge does not assert
reflection of syntactic equations.

[`toExpr_image` and `toExpr_subst`](../../../Silmaril/Calculi/SSABridge/Values/Thms.lean)
cover pure λSSA expressions directly. A simultaneous substitution on natural
numbers need only agree on typed positions in the source context.

In Neel’s [relational model](../../../Silmaril/SSA/Krishnaswami/Model/Rel/Thms.lean),
a computation denotes a set of finite returns. Choose any interpretation
`I : SSA.Interp S SSA.TypeModel.rel`. [`Relational.pack`, `environment`
and `step`](../../../Silmaril/Calculi/SSABridge/Relational/Defs.lean) tag base
values by their type, flatten the context product, and give the native
machine exactly the instruction graphs of `I`, with unit state.

- [`Relational.eval_iff` and `region_iff`](../../../Silmaril/Calculi/SSABridge/Relational/Thms.lean)
  characterize **every** runtime return. They exclude malformed outputs.
  The loop proof translates finite runs in both directions.
- `Relational.interp_eq_iff` characterizes equality of the source arrows
  in this model by equality of the compiled returns at every typed input.
  `eqv_region_iff` applies source soundness. `subst_region_iff` identifies
  substitution with reindexing the input. `expr_iff` gives the unique
  result of a pure expression.
- A relation with no finite returns does not distinguish blocking from
  divergence or faults. The earlier native fault and divergence theorems
  concern a different observation model.

## λ_lab and numbered exits

The bridge uses Neel’s [`LTm.D` and `Tm.C`](../../../Silmaril/SSA/Krishnaswami/Trans/Defs/Thms.lean)
and his [equational](../../../Silmaril/SSA/Krishnaswami/Trans/DEqv/Thms.lean)
and [denotational](../../../Silmaril/SSA/Krishnaswami/Trans/Denot/Thms.lean)
results. For arbitrary label trees, `labelRegion` returns the entire tag
at exit zero. A label term takes its argument at variable zero. A region
uses only the ambient variables.

[The label API](../../../Silmaril/Calculi/SSABridge/Labels/Thms.lean)
distinguishes literal substitution of values (`labelCode_subst`) from
equational substitution for the stoup (`labelCode_ssubst`). The stoup is
the distinguished label variable. `labelCode_eqv`, `labelCode_C` and
`labelCode_dispatch` carry the source equations and CPS round trip into
native LetIter.

A [source label record](../../../Silmaril/SSA/Krishnaswami/Lab/Record/Thms.lean)
`SSA.lty K` erases to a left-nested sum. Native decoding uses a right-nested
sum. [`repack`](../../../Silmaril/Calculi/SSABridge/Labels/Defs.lean)
converts the tags before dispatch, preserving the numbering.

| Exit | Source tag | Native tag |
| --- | --- | --- |
| 0 | right(payload) | left(payload) |
| 1 | left(right(payload)) | right(left(payload)) |
| j | j lefts followed by right | j rights followed by left |

`recordRegion_typed` keeps the value and exit contexts separate.
`recordRegion_eval_iff` recovers the exact source tag and state for every
native jump. In the [relational label API](../../../Silmaril/Calculi/SSABridge/LabelModel/Thms.lean),
`Relational.labelRegion_iff` and `labelArgument_iff` compare arbitrary
trees with `I.interpL`. `record_interp_eq_iff` proves that numbered jumps
at all typed inputs characterize equality of record regions in the model.
`leqv_record_iff` and `subst_record_iff` transport source equations and
substitution. An empty record has no possible return.

## The two EEC† fragments

Choose any interpretation in Neel’s
[relational EEC† model](../../../Silmaril/SSA/Krishnaswami/Model/RelEEC/Thms.lean).
The [EEC† bridge](../../../Silmaril/Calculi/SSABridge/EEC/Thms.lean) relates
his [first-order embeddings](../../../Silmaril/SSA/Krishnaswami/Trans/Fragments/Thms.lean)
to the same λSSA compiler. Names in this section are relative to
`Relational.EEC`. `direct` and `labels` interpret primitive actions
separately. The two sides of the model can assign different relations
to the same instruction.

| Source arrow | Native observation | Equality in this model |
| --- | --- | --- |
| `I.interpV v.toVal` | Value returned by `toExpr v` | `values_iff` |
| `I.interpC a.E` | Exit zero of `toRegion a` | `direct_iff` |
| `I.interpC u.toCmp` | Whole label tag at exit zero of `labelRegion u` | `labels_iff` |
| `I.interpC r.toCmp` for a record | Number and payload of each jump from `recordRegion r` | `records_iff` |

Each equivalence compares every typed input and native output. The reverse
direction uses injectivity of the source conversions to Kleisli form.
`direct_graph`, `region_graph` and `label_graph` recover the entire
relation at exit zero. They use heterogeneous equality because the two
presentations compute the input and result types by different recursions.
`records_subst_iff` handles reindexing. `labels_ssubst_iff` handles
substitution for the stoup.

`direct_of_eq` and `labels_of_eq` apply
[EEC† soundness](../../../Silmaril/SSA/Krishnaswami/EEC/Sound/Thms.lean).
Use an interpretation validating the selected uniformity rules.
`I.validates_none` suffices when there are none. The results cover the
embedded fragments and finite returns. They give neither a compiler for
arbitrary higher-order EEC† terms nor reflection of equation derivations.

## Parallel regions and action trees

Neel’s [`Ref.RTm`](../../../Silmaril/SSA/Krishnaswami/Ref/Term/Thms.lean)
extends λ_lab with parallel regions and ghost instructions.
[`Parallel.lower`](../../../Silmaril/Calculi/SSABridge/Parallel/Defs.lean)
compiles into LetParIter over the original signature `Op S`. A parallel
join becomes `let₂ (par left right) body`. Both branches see the same
ambient values. The body sees the right result at zero and the left at one.
This compiler supports arbitrary nesting and feedback. It returns `none`
on `inhale`, `exhale`, `observe` or `new` anywhere in the input.

- [`Parallel.lower_ofLab`](../../../Silmaril/Calculi/SSABridge/Parallel/Thms.lean)
  identifies the translation on ordinary labels and regions with
  `toParIter t.D`. `lower_typed` keeps the exact erased stoup type.
  `lower_subst` gives literal equality after simultaneous substitution,
  including the extra argument slot of labels and both binders of a join.
- [`Parallel.evaluate`](../../../Silmaril/Calculi/SSABridge/Trees/Defs.lean)
  supplies native `Derivation.denote` with the source actions,
  `Tree.dagger` and the model’s [scheduler](../../../Silmaril/SSA/Krishnaswami/Par/Interleave/Thms.lean).
  This uses an explicit `ParOp`. No commutativity, fairness or termination
  assumption is needed.
- [`Parallel.lower_den`](../../../Silmaril/Calculi/SSABridge/Trees/Thms.lean)
  gives one typing derivation for each successful compilation that works at
  **every** input. Its denotation is the entire source tree, transported
  along equality of the result carriers. `evaluate_value` gives the pure
  case. These results do not identify arbitrary derivations of erased code
  or justify the native symmetric parallel equations for an arbitrary scheduler.

## Assertion-bearing regions

[`Parallel.compile`](../../../Silmaril/Calculi/SSABridge/Ghosts/Thms.lean)
is total on `Ref.RTm`. Its result is a native LetParIter expression with
both `.term` and `.typing`. The ordinary and extended compilers use the same
[typed translation](../../../Silmaril/Calculi/SSABridge/TypedParallel/Defs.lean).
`lower_eq_emit` shows that erasing the ordinary compiler’s typing evidence
recovers `lower`. `ordinary_den` identifies that specific derivation.

The [extended instruction signature](../../../Silmaril/Calculi/SSABridge/Ghosts/Defs.lean)
includes the ordinary instructions via a native signature morphism. Four
new effectful opcodes carry the source ghost operation and, where applicable,
its assertion. Their argument is the tuple of the current values, in context
order. `unpack_tuple` recovers the original environment. Allocation returns
the source model’s representation of the fresh name. Assertions in this
signature are mathematical predicates. This translation gives them semantics
without requiring a decision procedure for them.

- `compile_den`, `compile_region` and `compile_label` equate the native
  `run` of the generated derivation with the source tree for every input.
  `compile_lower` and `compile_ofLab` identify the emitted syntax on
  the smaller languages, up to relabeling instructions.
- [`compile_subst` and `compile_ssubst`](../../../Silmaril/Calculi/SSABridge/Refinement/Thms.lean)
  compare [source substitution](../../../Silmaril/SSA/Krishnaswami/Ref/Subst/Thms.lean)
  with typed native substitution and label composition. `compile_subst_term`
  strengthens the comparison to literal syntax on ordinary instructions.
  In general, source substitution changes the context and predicate stored
  in an assertion. Native substitution changes the tuple passed to it.
- `holds_iff` preserves and reflects [semantic validity](../../../Silmaril/SSA/Krishnaswami/Ref/Judge/Defs.lean)
  for region and label typings and both equality judgments. Equality
  requires partial validity and framed machine agreement. `holds_of_der`
  transports [Neel’s soundness theorem](../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Thms.lean)
  under exactly its hypotheses on the machine, state algebra, specifications
  and user equations. This gives no converse from validity to derivability.

## Spawning and residual threads

In Neel’s [`Ref.STm`](../../../Silmaril/SSA/Krishnaswami/Ref/Spawn/Defs.lean),
a computation may leave threads running when it returns. The
[native translation](../../../Silmaril/Calculi/SSABridge/Spawn/Defs.lean)
uses LetParIter for sequencing, parallel joins, cases and feedback.
Two instruction forms receive the current context as a tuple.

| Native call | Payload | Interpretation |
| --- | --- | --- |
| `Call.region` | Typed ordinary or assertion-bearing code | Run it and attach an empty residual thread. |
| `Call.start` | A typed unit-valued child block | Close the child’s own threads and schedule the resulting tree as a thread of the parent. |

`Spawn.depth` counts nesting through child blocks. At depth zero the
child type is empty. Each child carries native code for a smaller depth.
This makes the interpreter recursive on the code’s static nesting. It puts
no bound on loop iterations or on how many threads a loop creates.
Both kinds of call are conservatively marked effectful.

The interpreter uses Neel’s [`seqS` and `iterS`](../../../Silmaril/SSA/Krishnaswami/Par/Spawn/Defs.lean)
and [`joinP`](../../../Silmaril/SSA/Krishnaswami/Par/SpawnEquiv/Defs.lean).
Native sequencing races residual work against the continuation. The
correspondence uses the source unit laws without assuming associativity
of this scheduling operation.

- [`Spawn.compile_den`](../../../Silmaril/Calculi/SSABridge/Spawn/Thms.lean)
  gives equality of the entire tree, including the residual thread at
  every return. `emit_den` allows any sufficient static depth.
  `close_den` compares results after running the residual work.
- `Spawn.subst` is a new operation on the source spawning syntax.
  `depth_subst` and `den_subst` check its effect on nesting and inputs.
  `compile_subst` compares it with simultaneous native substitution.
  This comparison is semantic because child blocks capture their inputs.
- `holds_iff` preserves and reflects safety, including the postcondition
  on residual work. `close_triple` transports [Neel’s closed-program
  triple](../../../Silmaril/SSA/Krishnaswami/Ref/Spawn/Thms.lean) with the
  same hypotheses. It does not imply termination.

## Checks

```sh
lake build --wfail +Silmaril.Calculi.SSABridge.Thms +Silmaril.Calculi.SSABridge.Examples.Thms
```

[Checked examples](../../../Silmaril/Calculi/SSABridge/Examples/Thms.lean)
cover pair-binder order, a compiled loop taking exactly one feedback edge
before returning its captured argument, a λ_lab projection jumping to exit 1,
and distinct hidden sum annotations that erase to the same code.
`discardTag_eec` proves that changing such an annotation leaves the
relational EEC† arrow unchanged.
`joinActions_code` and `joinActions_tree` check the generated parallel
syntax and the exact scheduled tree for two effectful instructions.
`watch_code` and `watch_tree` check an observation against a captured
input. `watch_subst_distinct` demonstrates the failure of literal
commutation when substitution removes an assertion’s only input.
`background_tree` shows the residual thread of a parent that returns
unit after spawning a child to perform an action on the captured input.
