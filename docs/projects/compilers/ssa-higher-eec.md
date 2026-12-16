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

## References and checks

Krishnaswami’s notes draw on Egger, Møgelberg and Simpson,
[Linear-use CPS translations in the enriched effect calculus](https://arxiv.org/abs/1209.4268v2),
and Ghalayini and Krishnaswami,
[The denotational semantics of SSA](https://arxiv.org/abs/2411.09347v2).
The source models and soundness theorems are in
`lean/SSA/Model/{RelEEC,ConsistentEEC}.lean` and `EEC/Purity.lean`.

```sh
make check CHECK_TARGETS="+Silmaril.SSA.HigherEEC.Thms +Silmaril.SSA.HigherEEC.Examples +Silmaril.SSA.HigherEEC.Realization +Silmaril.SSA.HigherEEC.ObstructionsThms"
for entry in Thms Examples Realization ObstructionsThms; do
  lake env leanchecker --fresh "Silmaril.SSA.HigherEEC.$entry" || exit 1
done
```
