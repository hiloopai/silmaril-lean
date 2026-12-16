# Higher-order values in Neel Krishnaswami’s EEC†

**Neel Krishnaswami** developed the calculus, models and original proofs in
*ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`. The
[attribution and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md)
records the Lean tree and third-party provenance. The procedure encoding,
comparison proofs and relational counterexample here are new Silmaril work.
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

## Why forcing a thunk can be impure

[Examples.resume](../../../Silmaril/SSA/HigherEEC/Examples.lean)
formalizes the remark after `notes/proofs.md` §8.12 at unit input and
output. It unpacks its incoming returner and forces a stored `U (F 1)`.
There is no primitive instruction, `iter` or `fix` in the term.
In the relational model, choose the empty relation for the stored thunk.
The computation cannot return the unit, whereas a pure Kleisli map must.
`resume_not_pure` and `resume_no_pure_equivalent` prove the distinction
for signatures with no pure instructions. The latter uses the full
syntactic-purity theory. This refutes the proposed relaxation of the
purity **criterion**. It does not refute every individual uniformity
equation involving an impure map.

## References and checks

Krishnaswami’s notes draw on Egger, Møgelberg and Simpson,
[Linear-use CPS translations in the enriched effect calculus](https://arxiv.org/abs/1209.4268v2),
and Ghalayini and Krishnaswami,
[The denotational semantics of SSA](https://arxiv.org/abs/2411.09347v2).
The source models and soundness theorems are in
`lean/SSA/Model/{RelEEC,ConsistentEEC}.lean` and `EEC/Purity.lean`.

```sh
lake build --wfail +Silmaril.SSA.HigherEEC.Thms +Silmaril.SSA.HigherEEC.Examples
lake env leanchecker --fresh Silmaril.SSA.HigherEEC.Thms
lake env leanchecker --fresh Silmaril.SSA.HigherEEC.Examples
```
