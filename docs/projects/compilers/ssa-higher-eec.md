# Higher-order values in Neel Krishnaswami’s EEC†

**Neel Krishnaswami** developed the calculus, models and original proofs in
*ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`. The
[attribution and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md)
records the Lean tree and third-party provenance. The procedure encoding,
higher-order language, comparisons and counterexamples here are new Silmaril work.
They make no corrections to the pinned formalization.

## Storing a procedure

Krishnaswami's `notes/lambda-iter-and-eec.md` §§2.1–2.4, 6 and 7 item 5
distinguish a stored procedure from a captured stoup. The source value
types include linear maps `P ⊸ Q` and omit unrestricted function types
`A → B`. The computation types include powers `A ⇒ Q`.

Import [Thms](../../../Silmaril/SSA/HigherEEC/Thms.lean).
Names below belong to `Silmaril.SSA.HigherEEC`.

* `Native.Fun A P Q` abbreviates `P ⊸ (A ⇒ Q)`. A call takes a
  cartesian parameter of type `A` and a computation of type `P` in
  the caller's stoup. The stored value cannot capture that stoup.
* `Native.close` and `call` bind and supply both arguments.
  `call_close` gives value substitution followed by stoup substitution.
  `close_call` recovers the original procedure. At value level,
  `Native.lam`, `app`, `beta` and `eta` implement `A → (P ⊸ Q)`.
* For an effectful instruction from `A` to `B`, `Native.labelOp`
  stores the procedure `(B ⇒ R) ⊸ (A ⇒ R)`. Pass a continuation
  and a parameter to recover the primitive by `call_labelOp`.
  `directOp` and `call_directOp` do the same for the direct operation
  with input stoup `I` and result `F B`.

These are [derived equations](../../../Silmaril/SSA/HigherEEC/Native.lean)
in the source syntax for **every** uniformity side condition, including
the theory without uniformity. They use `lean/SSA/EEC/{Syntax,Eqv,SubstLemmas}.lean`.

## What the value denotes

Write `C(P,Q)` for the enriched hom in Krishnaswami's model
(`notes/proofs.md` §§8.1, 8.3–8.4). In **every** such model,
[homPower](../../../Silmaril/SSA/HigherEEC/Power.lean) gives a bijection

```text
V(Γ × A, C(P,Q)) ≃ V(Γ, C(P, A ⇒ Q)).
```

It is natural in the context. `homCopower` gives the dual presentation
`C(A · P,Q)`. Neither requires a cartesian closed base. With
`MonoidalClosed V`, `powerIso` identifies the ordinary exponential
`C(P,Q)^A` with `C(P, A ⇒ Q)`. `Native.interp_close`, `interp_call`,
`interp_lam` and `interp_app` compute the interpretations.
This uses `lean/SSA/Cat/Model.lean`, `EEC/Sem.lean` and
[StrongIndexed](../../../Silmaril/SSA/StrongIndexed/README.md) for
currying on the right.

[storedEquiv](../../../Silmaril/SSA/HigherEEC/Instructions.lean)
is a bijection of entire instruction interpretations. Base sorts and
pure operations are unchanged. Each of the two independent effects is
represented by a closed value. `run_store` recovers its action in any
context. `interp_labelOp` and `interp_directOp` identify these values
with the denotations of the derived terms. This recodes semantics.
The derived terms themselves still use the source primitive in their bodies.

## Adding arbitrary value functions

The native encoding applies when the result is a linear hom. To also
support functions returning arbitrary values, import the same theorem
header. This extension addresses the departure from EEC in §7 of
`notes/lambda-iter-and-eec.md`. It uses Krishnaswami’s enriched model
and both of its iterators (`notes/proofs.md` §§8.1–8.7, 8.12).
It additionally assumes a cartesian closed value category
(`MonoidalClosed V`). It works with generalized elements, without
assuming that global points distinguish maps.

| API | Role |
| --- | --- |
| [Value, Computation](../../../Silmaril/SSA/HigherEEC/Types.lean) | Ordinary arrows `.fn A B` are values. Their arguments and results can themselves contain arrows, powers, copowers and linear homs. |
| [Term](../../../Silmaril/SSA/HigherEEC/Terms.lean) | `Term K X Y` denotes a value in context `X`. A computation with stoup `P` and result `Q` has type `Term K X (.hom P Q)`. `comp` substitutes a value context, `seq` composes linear maps in the same context. |
| [Ports](../../../Silmaril/SSA/HigherEEC/Ports.lean) | A binary tree gives the payload sum, the sum of returners and the product of labels. The empty tree uses zero, empty and top respectively. Single leaves have no padding. |
| [eval](../../../Silmaril/SSA/HigherEEC/Semantics.lean) | A source interpretation and an environment of extra closed constants determine a map between the interpreted value types. |
| [Eqn](../../../Silmaril/SSA/HigherEEC/Equations.lean), [sound](../../../Silmaril/SSA/HigherEEC/Sound.lean) | Every derivation yields equality of interpretations. This includes βη, context substitution, both feedback laws for each of unfolding, naturality, diagonal and uniformity, and the full native equations with syntactic purity. |

`Term.value` and `Term.compute` accept whole native judgments.
`valObj_ofValue`, `compObj_ofComputation`, `context_eq` and `stoup_eq`
compare their types. `eval_value` and `eval_compute` compare the maps
across those equalities. `value_iff` and `compute_iff` preserve **and
reflect** denotational equality in each such model.
`Eqn.from_toPower` and `Eqn.to_fromPower` prove that the conversion
between the general function and the native procedure representation
is invertible in the syntax. `eval_toPower` and `eval_fromPower`
identify the conversion with `powerIso`.

The higher-order uniformity rules require a commuting square and a
value map on payloads. `mapRet_pure` and `mapLab_pure` show that the
two lifts have pure Kleisli form. The lift on labels reverses direction.
There is no requirement that the loop body itself be pure.

### Worked examples

`Examples.square A` captures an endofunction and returns the function
that applies it twice. `square_apply` computes this on an arbitrary
argument in the relational model. `square_loop` uses the first port
to square the function, sends the result around the back edge to the
second port and exits on the next pass. `square_labels` proves the
dual label equation. Their [syntactic proofs](../../../Silmaril/SSA/HigherEEC/Derived.lean)
use `Eqn.twoStep` and `Eqn.twoLabels`, which eliminate the intermediate
port for **any** linear procedure by unfolding and βη alone.

This is an explicit-substitution language. Soundness does not establish
completeness, syntactic conservativity over EEC†, or a translation of
arbitrary higher-order functions to first-order SSA. The value context
is cartesian. The linear stoup remains separate. No rule captures a
live label as data or asserts higher-order dominance.

## Eliminating primitive instructions

Krishnaswami proposes a value type for a label-side instruction in
`notes/lambda-iter-and-eec.md` §7 item 5. The
[structural translation](../../../Silmaril/SSA/HigherEEC/Expansion.lean)
implements this design for the whole native language. Names in this
section belong to `Expansion`. For an instruction with data profile
`A, B`, the closed symbols have the following types.

| Symbol | Type | Use |
| --- | --- | --- |
| `Symbol.pure` | `A → B` | Apply to the value argument. |
| `Symbol.direct` | `A → (I ⊸ F B)` | Apply to obtain the computation with empty stoup. |
| `Symbol.label` | `A → ((B ⇒ R) ⊸ R)` | Apply, then supply the continuation by linear composition. |

`bare S` has the original base types and **empty** primitive operation
types. `expandV` and `expandC` translate every constructor in
`lean/SSA/EEC/Syntax.lean` to `Code S` over that signature.
Binders use explicit context maps. `retPorts` and `labPorts` keep the
source tree shape, including nullary types. The interpretation proof
compares the actual copower witnesses used by `iter` and `fix`.
It uses the source transport lemmas in `EEC/DualSem.lean`.

With a closed base,
[`symbolsEquiv`](../../../Silmaril/SSA/HigherEEC/Symbols.lean) is a bijection between source interpretations and
assignments of base types and closed function values. Its inverse
`restore` uncurries **arbitrary** such assignments.
[The exactness theorems](../../../Silmaril/SSA/HigherEEC/ExpansionThms.lean)
state three consequences.

* `expandV_agrees` and `expandC_agrees` identify the translated
  maps with Krishnaswami’s `interpV` and `interpC` across the type
  equalities. `expandV_eq` and `expandC_eq` compare with the
  whole-judgment embedding.
* `value_valid_iff` and `compute_valid_iff` quantify over **every**
  base assignment and environment in a fixed closed EEC† model.
  Validity before and after expansion is equivalent.
* `expandV_sound` and `expandC_sound` give semantic soundness for
  the native equational theory with syntactic purity. They do not
  assert a translation of native derivations into `Eqn` derivations
  between structurally expanded terms.

In the relational example `Examples.switch`, one unit instruction
always returns on the direct side. `invoke_iff` computes success at
the label call after expansion. `same_direct` and `different_labels`
prove that the direct interpretation alone cannot determine the
label-side behavior in a general model.

## Higher-order procedures and the first-order fragments

Import [Realization](../../../Silmaril/SSA/HigherEEC/Realization.lean)
separately. It applies [StrongIndexed](../../../Silmaril/SSA/StrongIndexed/README.md)
to the extended types and terms. This is a consequence of its solution to
`notes/proofs.md` §§8.9–8.10. It uses the existing monad, algebra
construction, iterators and fragment translations.

In [Kleisli](../../../Silmaril/SSA/HigherEEC/Kleisli.lean),
`procedure d p q Γ` is a bijection. Supply a model `M`, a strong
monad `T`, an indexed equivalence `d` from the direct fragment to
`T`, and witness copowers `p` and `q` of the unit by `A` and `B`.
For their objects `P` and `Q`, the result is

```text
V(Γ, C(P,Q)) ≃ V(Γ × A, T B).
```

This commutes with context substitution, pure lifts and sequencing.
`procedureIso` makes it an object isomorphism with `(T B)^A` when
the base is closed. The functions in this bijection are semantic maps.
Surjectivity does not assert every map is definable by a term.

The namespace `Realization` specializes to
`StrongIndexed.Closed.elgotModel L`. Supply a strong Elgot monad `L`
on a cartesian closed distributive base with equalizers, and
coequalizers in its Eilenberg–Moore category. As in StrongIndexed, the
object universe is `max u v` and the hom universe is `v`.

* `retIso` and `labIso` identify the two procedure objects with
  the same exponential. On labels the input and output are reversed.
  `retIso_apply` and `labIso_apply` identify uncurrying with `retK`
  and `labK`.
* `retK_eq_iff` and `labK_eq_iff` reflect equality of maps.
  `retK_map` and `labK_map` give the monad unit. `retK_seq` and
  `labK_seq` give bind with the shared context. `retK_iter` and
  `labK_fix` give exactly the parameterized iteration of `L`.
* `direct_iff`, `labels_iff` and `region_iff` compare the
  higher-order interpretation of embedded λ_iter terms, λ_lab label
  terms and regions with their first-order Kleisli interpretations in
  both directions. `expanded_direct_iff`, `expanded_labels_iff` and
  `expanded_region_iff` do the same for structural expansion. These
  are equalities in each fixed interpretation.
  Use `StrongIndexed.interp` to choose common instructions for both
  sides. An arbitrary EEC† interpretation can assign two different
  effects to the same instruction.

## Why forcing a thunk can be impure

[Examples.resume](../../../Silmaril/SSA/HigherEEC/Examples.lean)
formalizes the remark after `notes/proofs.md` §8.12 at unit input and
output. It unpacks its incoming returner and forces a stored `U (F 1)`.
There is no primitive instruction, `iter` or `fix` in the term.
In the relational model, choose the empty relation for the stored thunk.
The computation cannot return the unit, whereas a pure Kleisli map must.
`resume_not_pure` and `resume_no_pure_equivalent` prove the distinction
for signatures with no pure instructions. The latter uses the full
syntactic-purity theory. `resume_no_higher_pure_equivalent` carries the separation
through `Eqn` with no extra constants. This refutes the proposed relaxation of the
purity **criterion**. It does not refute every individual uniformity
equation involving an impure map.

## Limits of function encodings

Import [ObstructionsThms](../../../Silmaril/SSA/HigherEEC/ObstructionsThms.lean)
separately. These are new counterexamples about extending the type
grammar in `notes/lambda-iter-and-eec.md` §7. They explain two different
limits of the native procedure construction. Names belong to
`Obstructions`.

**The base may lack exponentials.** In `setsInterp`, value objects are
finite subsets of ℕ and the whole space. A map is an inclusion,
product is intersection and sum is union. Base sort `n` denotes
`{n}`. The computation category `pointModel` has one object with a
terminal hom object. It has all the native connectives and both
iterators. An exponential for `base 0 → zero` would have to be
disjoint from `{0}` and contain every other singleton. There is no
such value object. `no_context_arrow` proves failure using only the
empty and single-variable native contexts. `no_exponential` and
`model_without_closure` state the categorical consequences. To work
with this example, open the scopes `CategoryTheory.SemilatticeInf`
and `Silmaril.SSA.HigherEEC.Obstructions`.

**The native grammar may lack a type for an existing exponential.**
Use Set with one base sort interpreted as ℕ. By `data_countable` and
Cantor’s diagonal argument, `no_data_encoding` excludes an injection
from the full interpretation of `base () → base ()` into any
first-order data type. This holds for any EEC† computation category
over this base. `no_data_retraction` specializes to Krishnaswami’s
relational model. With `pointModel`, every native linear hom is a
singleton. `native_countable` and `no_native_encoding` then extend
the obstruction to **every** native value type.

The second argument concerns all mathematical functions. It leaves open
encodings of the functions denoted by terms, including translations that
use a finite collection of function bodies. Neither example excludes
the procedure encoding for arrows returning linear maps.

## Structural values and separate resources

The final open question on EEC† in Krishnaswami’s *A commutative state
monad over heaps*, `notes/heap-monad.md` §6, concerns two products.
The ordinary EEC† rules duplicate their value context. Heap-local
strength is for **separating** tensor. The new
[structural interpretation](../../../Silmaril/SSA/HigherEEC/ResourceThms.lean)
uses Set as the cartesian base and puts resource families in the
computation category. Names below belong to `Structural`.

* [model](../../../Silmaril/SSA/HigherEEC/Structural.lean) generalizes
  Krishnaswami’s `KleisliModel.algModel` in
  `lean/SSA/Model/KleisliModel.lean`. Given a locally small computation
  category with small products and coproducts and objects `I, R`, it
  constructs an ordinary `SSA.Model (Type u)`. Computations are
  families of actual arrows, indexed by the structural context.
  Powers and copowers are indexed products and coproducts.
* [familyProducts and familySums](../../../Silmaril/SSA/HigherEEC/Families.lean)
  handle arbitrary small external indexing sets in
  [HeapSlice](../../../Silmaril/SSA/HeapSlice/README.md). Product entries
  have one footprint and a single finite support for the whole tuple.
  Sum tags are discrete. Both constructions include empty families.
* [algebraProducts and algebraSums](../../../Silmaril/SSA/HigherEEC/AlgebraSums.lean)
  lift the existence results to Eilenberg–Moore algebras. For sums,
  coequalizers of algebras suffice. The free algebra on joint generators
  is quotiented by the action equations of the individual summands.
* [resourceModel](../../../Silmaril/SSA/HigherEEC/Resource.lean) uses
  any monad `T` on nominal families whose algebras have coequalizers.
  Choose a resource interface `X`. The unit object is the free algebra
  on `X` and the answer object is terminal. `bundleIso` identifies
  `bundle X B` with the separating tensor of a discrete value set
  `B` at the empty footprint and `X`. `freeCopies` compares free
  algebras on those bundles with EEC† copowers.
* `arrows` identifies the entire direct hom-set at context `Γ` and
  result `B` with resource maps `bundle X Γ → T (bundle X B)`.
  `pointArrow_unit` and `pointArrow_bind` give return and sequencing.
  `doubled` uses the existing StrongIndexed product with the dual to
  obtain both feedback operators **given** an iterator for the direct
  fragment.

These structural contexts do not contain arbitrary owned resources.
The construction neither identifies the two heap products nor assumes
strength for the cartesian product of heaps. It does not change the
source typing discipline to permit duplication of a linear heap.

### Local heap commands and feedback

[HeapModel](../../../Silmaril/SSA/HigherEEC/HeapModel.lean) discharges the
coequalizer and iteration requirements using
[HeapLocal](ssa-heap-local.md). Fix a type of atoms `A` with decidable
equality and infinitely many elements, a nominal separation algebra
`H` with `HeapLocal.Store A H`, and a family `X` over `H`. This covers
Krishnaswami’s `SSA.Heap A` and `HeapSlice.ValueHeap A V` for arbitrary
nominal cell values `V`. All these types and the external parameter
sets are small.

* `heapBase X b` has computation category `HeapLocal.Algebra.Alg A H b`.
  `heapEquiv X b` identifies its direct indexed fragment with
  [actions](../../../Silmaril/SSA/HigherEEC/HeapIndexed.lean).
  A command returning a `B` takes an owned `X` to a local computation
  returning a tag in `B` and a new `X`. Its final footprint can differ
  from the initial one. The bijection preserves substitution, pure
  maps, case analysis and sequencing. It works in both modes.
* For partial computations (`b = true`), [loop](../../../Silmaril/SSA/HigherEEC/HeapLoops.lean)
  fixes the external context, moves the two tags outside the resource
  bundle and feeds the resulting branch to `HeapLocal.iter`.
  `loop_hits` characterizes successful restricted outcomes by finite
  approximations. [loop_fix, loop_bind, loop_diag and loop_uniform](../../../Silmaril/SSA/HigherEEC/HeapLoopsThms.lean)
  derive the four Elgot laws. `actionIter` also commutes with
  substitution of parameters.
* `heapModel X` pairs the algebra model with its dual. Its objects are
  pairs of algebras with the second component contravariant.
  `heapDirect` and `heapLabel` each recover every indexed command.
  `heap_itD` and `heap_itL` identify the two feedback operators with
  the same heap loop. They impose no agreement between the two
  interpretations of a primitive instruction.
* A singleton loop state can always jump back to itself with exit
  type `Empty`. In partial mode `loop_forever` computes bottom. In
  total mode (`b = false`), `no_total_exit` and `no_total_iter` rule
  out **any** iterator on an indexed fragment equivalent to total
  commands when `X` has an element.

### Typed heap programs

[HeapTerms](../../../Silmaril/SSA/HigherEEC/HeapTerms.lean) applies the
copower bijection `indexedProcedure` to both fragments.

* `heapRet` and `heapLab` interpret procedures as functions of the
  context and input payload returning a heap command. The label types
  appear in reverse order. For each interpretation and environment,
  `heapRet_eq_iff` and `heapLab_eq_iff` reflect equality of the EEC†
  denotations. The two `_map` lemmas give pure lifts. The `_seq`
  lemmas pass the resulting heap and tag to the next procedure.
  `heapRet_iter` and `heapLab_fix` give the actual local iteration.
* `interp_direct`, `interp_label` and `interp_region` identify
  first-order λ_iter terms, λ_lab labels and regions with their
  translations into this model, using Krishnaswami’s
  `lean/SSA/Model/{KleisliFragments,Transport}.lean`.
  Heterogeneous equality accounts for the interpreted type and context
  equalities. `heapInterp` installs a common instruction assignment.
  `heapInterp_direct` and `heapInterp_label` recover that assignment.

In [HeapPrograms](../../../Silmaril/SSA/HigherEEC/HeapPrograms.lean),
`runStored` is a term whose value context supplies the loop body.
It has no primitive effects in its syntax. `stored_call` proves that
passing a semantic command family as this value recovers the original
commands. `runStored_apply` computes the resulting loop.

The [cell example](../../../Silmaril/SSA/HigherEEC/HeapExample.lean)
uses Krishnaswami’s points-to family. Supply a procedure that takes a
count and an owned cell. At zero it returns the unit. Otherwise it
uses `HeapLocal.write` to change a numeric value by a function
`u : ℕ → ℕ`, decrements the count and jumps back.
`Cell.repeatWrite_run` proves that after `n` passes the restricted
outcome is the same cell with the original number transformed `n`
times and no fresh names. `Cell.double_twice` computes 3 → 6 → 12.
The command is supplied through a semantic input. This example makes
no claim that a closed term without instructions can synthesize a write.

### How the structural interpretation uses separating closure

Import [HeapConnectivesThms](../../../Silmaril/SSA/HigherEEC/HeapConnectivesThms.lean)
separately. This answers the comparison question in the heap note §6
for **discrete external contexts**. For arbitrary small `B` and stoup
algebras `P, Q`, write `D B` for the discrete heap family at the empty
footprint, `F` for the free algebra functor and `U` for the forgetful
functor. Write `[P,Q]` for the separating linear internal hom. Then
`contextSections` gives the bijection

```text
(B → Alg(P,Q)) ≃ HeapSlice(D B, U [P,Q]).
```

* `section_pick` evaluates a parameter and `section_reidx` substitutes
  a pure context map. `section_apply` evaluates the linear map on the
  stoup. Equivalently, `linearRight_iff` proves that a slice map
  `D B ⊗ U P → U Q` is linear in its second argument exactly when
  it comes from a **unique** family of algebra homomorphisms.
* `heapSections` identifies every contextual hom of the partial
  doubled model with a pair of sections, from `P₁` to `Q₁` and from
  `Q₂` to `P₂`. `heapSections_reidx` identifies context substitution
  with precomposition on both sections. This applies to higher-order
  judgments, including those whose stoup is not a free algebra.
* `heapLimits` and `heapColimits` give all small limits and colimits
  of heap algebras. In any braided monoidal closed category,
  [Linear.tensorColimit and Linear.homLimit](../../../Silmaril/SSA/HigherEEC/LinearConnectives.lean)
  show that a coproduct of tensor units acts by copowers when tensored
  and by powers as the domain of the internal hom. `literalColimit`,
  `branches_literal` and `evaluate_literal` identify these universal
  properties with HeapLocal’s maps at `F (D B)`.

[HeapLocal.Algebra](../../../Silmaril/SSA/HeapLocal/Algebra/Thms.lean)
supplies the separating tensor, closure and braided free functor.
Its [structural comparison](../../../Silmaril/SSA/HeapLocal/Structural/Thms.lean)
supplies `structuralCopower`, `structuralPower`, `feedbackCopower` and
`feedbackPower`. On the free stoup `F X`, `freeCopies_eq` proves that
the following composite equals the **same isomorphism** used by
`pointArrow` and `heapEquiv`.

```text
∐ (i : B), F X  ≅  F (D B) ⊗ F X  ≅  F (D B ⊗ X)  ≅  F (bundle X B)
```

`feedback_return` and `feedback_label` check the direct and opposite
components. None of these identifications turns a general heap family
into a duplicable value, or an arbitrary internal-hom element with
nonempty footprint into a closed procedure. The base remains Set.

## References and checks

Krishnaswami’s notes draw on Egger, Møgelberg and Simpson,
[Linear-use CPS translations in the enriched effect calculus](https://arxiv.org/abs/1209.4268v2),
and Ghalayini and Krishnaswami,
[The denotational semantics of SSA](https://arxiv.org/abs/2411.09347v2).
The source models and soundness theorems are in
`lean/SSA/Model/{RelEEC,ConsistentEEC}.lean` and `EEC/Purity.lean`.

```sh
make check CHECK_TARGETS="+Silmaril.SSA.HigherEEC.Thms +Silmaril.SSA.HigherEEC.Examples +Silmaril.SSA.HigherEEC.Realization +Silmaril.SSA.HigherEEC.ObstructionsThms +Silmaril.SSA.HigherEEC.HeapExample +Silmaril.SSA.HigherEEC.HeapConnectivesThms"
for entry in Thms Examples Realization ObstructionsThms HeapExample HeapConnectivesThms; do
  lake env leanchecker --fresh "Silmaril.SSA.HigherEEC.$entry" || exit 1
done
```
