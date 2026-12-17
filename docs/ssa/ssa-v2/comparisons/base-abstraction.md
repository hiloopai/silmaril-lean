# Base S2 · Does equality of constant labels imply equality of their bodies?

**Neel Krishnaswami**, *ssa-v2*, [notice][notice], revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. Compare
`notes/lab-assertions.md` §§4, 6.1 (S2), `notes/lab-assertions-theory.md`
§1.3 and `lean/SSA/Ref/Sound.lean`. The tests and proofs here are new.

With the original five heap contracts, **weakening of every base judgment
is equivalent to the converse of lambda congruence for constant labels
taking one location**. In the converse, the bodies are compared in
the *extended* context. The input can be restricted to locations fresh
for the old environment. The [inline counterexample](inline-independence.md)
refutes this converse even with the original contracts.

| Question | [Public API in `SSA.BasePreservation.Abstraction`][api] |
| --- | --- |
| What does a lambda typing establish? | [`body`][body] recovers its body typing in the same mode with the same assertion and no effect promises. [`constant`][constant] restores the **label** grade of a constant function given the original typing. |
| Can an equation go under a constant lambda? | [`constant_eq`][constant] takes a region equation. For any argument sort and label grade, ordinary partial typings of **both** weakened bodies are necessary and sufficient. |
| Can one open a lambda equation? | [`specialize`, `reflect`, `visible`][reflect] handle a pure actual, a proof weakened by the domain, or inputs where all argument names are already visible. `reflect_type` and `visible_type` recover even the full body grade. |
| How much reflection would settle S2? | [`weakening_iff`, `fresh_iff`, `failure`][reduce] include all modes, grades and all four judgment forms. Any failure produces an inhabited fresh input and equal constant labels at **every** grade. |
| Does this hold for arbitrary allocation contracts? | **No.** [`Imprecise.counterexample`][example] gives equal labels whose typed bodies have no derivable equation. `Imprecise.scheduler` gives a total deterministic nonblocking label whose body has no deterministic typing in either mode. |

All results use `Std.model N` and `HeapTypicality.effects N` with infinitely
many decidable names. The first two rows allow arbitrary contracts.
`constant_eq` requires an empty equation table. The next two use
`Std.specs N`. The last changes only [allocation][weak] to allow any
pointer when storing a pointer. All base rules are available, including
effect transfer, read-only invariance and parallel typing. This adds no
[parallel equation rule](base-par-beta.md).

## Why the equivalence is useful

[Delay][delay] binds the region as a unit label *outside* the lambda,
then ignores the new argument and calls that label. Unit introduces no
names. Congruence compares the two delayed labels. Ordinary body
typings justify inlining by stoup and arrow β. Thus `at_site` already
proves the label equation at **every** [candidate replacement
site](base-address-test.md), even without a producer typing at the
stronger fresh exit.

For the converse direction, weakening a label equation lets us call
both labels on the newest variable. Contracting both applications
gives the body equation. Calling them on a value of the old context
alone cannot supply this fresh argument.

## Public client

```lean
import Silmaril.SSA.BasePreservation.Abstraction.Thms

open SSA SSA.Ref SSA.BaseStructure SSA.BasePreservation
open SSA.BasePreservation.Escape (Proven)

-- The single reflection property suffices even for a total typing or a label equation.
example (h : Abstraction.ReflectsConstants ℕ) (j : Escape.Site.J ℕ)
    (A : SSA.Std.sig.Ty) (d : Proven j) : Proven (wk A j) :=
  Abstraction.weakening_iff.mpr h j A d

-- The imprecise contract really does separate label and body equations.
example : ¬ Der (Weakening.specs ℕ) (HeapTypicality.effects ℕ)
    (wk Escape.Addr (Weakening.equation ℕ)) :=
  (Abstraction.Imprecise.counterexample ℕ .one).2

#check Abstraction.constant_eq
#check Abstraction.visible_type
#check Abstraction.fresh_iff (N := ℕ)
```

```sh
mod=Silmaril.SSA.BasePreservation.Abstraction.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/BasePreservation/Abstraction/Thms.lean
[body]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Abstraction/Body.lean
[constant]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Abstraction/Constant.lean
[delay]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Abstraction/Delay.lean
[reflect]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Abstraction/Reflect.lean
[reduce]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Abstraction/Reduction.lean
[example]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Abstraction/Example.lean
[weak]: ../../guides/ssa-base-structure.md#counterexample-to-general-weakening-13
