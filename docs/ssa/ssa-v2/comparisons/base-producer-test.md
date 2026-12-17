# Base S2 · Test the producer without a caller

**Neel Krishnaswami**, *ssa-v2*, [notice][notice], revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.10 and 6.1,
`notes/lab-assertions-theory.md` §1.3,
`notes/lab-assertions-proof.md` §1.3 and
`lean/SSA/Ref/{Replace,Sound}.lean`. These syntactic proofs are new.

**Unrestricted weakening is equivalent to preserving one class of
unframed producer equations when adding a single location.**
No continuation, caller frame or restrictive exit occurs in this test.
The [inline producer](inline-independence.md) fails even on fresh entries.

| Question | [Public API in `SSA.BasePreservation.ProducerTest`][api] |
| --- | --- |
| What is the test? | [`equation`][defs] compares the implementation directly with `RTm.specTm` at unrestricted return. [`normalize`, `before`][forward] derive it in the original context from the producer typing alone. |
| Can the caller demand more? | [`callers_iff`][caller] gives necessity and sufficiency at fixed actual arguments, assuming only an ordinary partial typing of the implementation there. `call`, `substitute`, `weaken` give the original comparison at every typed caller. |
| What if the producer cannot be retyped at the stronger fresh exit? | [`alternative`, `certified`][alternative] allow equivalent code and any comparison exit. `observed` works on the [escaping pointer](base-coarse-observe.md) without a certificate for the original code. |
| What would refute S2 for the original contracts? | [`weakening_iff`, `escaping_iff`, `failure`][reduction] cover all four judgments. A failure needs an inhabited escaping producer with both ordinary typings, whose **equation** fails on the fresh location input. |
| Is the [parameterized rule](base-parameters.md) conservative? | `conservative_iff` proves that eliminating the extra inference from all derivations is equivalent to S2. |

All rows use the five `Std.specs`, empty equation table,
`HeapTypicality.effects` and infinitely many decidable names.
A [producer][code] has a pointwise exact input and a unique result
and owned heap per name in the postcondition. Its original typing is
total and nonblocking with a witness fresh for its parameters.
In `Escaping`, every such witness occurs in the result or heap.
The [weakened typing](base-escape.md) still measures freshness against
the original parameters. Reapplying replacement directly would require
freshness against the added location too.

## Why the caller can be removed

1. [Split a binding][compose] at permissive exits. Frame the interface,
   take unions of its admitted inputs and hide any extra witnesses.
   This works through active read-only invariance and both changes of grade.
2. [Extract the same binding][statement] from the written exhale, generation
   and inhale. Under these binders the extra jump to the continuation
   is a [value expansion with a section](base-bind-beta.md). This proof
   uses the original typing under each binder without assuming S2.
3. Combine the two interfaces and [change the comparison exit](base-change-exits.md).
   Conversely, instantiate the caller with an immediate return and eliminate
   it by arrow η and stoup β. Apply the [one-location reduction](base-address-test.md).

The two endpoint typings are still required. The continuation can contain
parallel nodes. This gives no [congruence for changing a parallel thread](base-par-beta.md).
The [negative result with weaker allocation](../../guides/ssa-base-structure.md)
uses a different contract.

## Public client

```lean
import Silmaril.SSA.BasePreservation.ProducerTest.Thms

open SSA SSA.Ref SSA.Std SSA.BaseStructure SSA.BasePreservation
open Escape (Addr Proven)

-- Return a private pointer despite forgetting the contents of its temporary cell.
example : Proven (ProducerTest.fresh (Coarse.code ℕ)) := by
  apply (ProducerTest.fresh_iff (toDer Coarse.total)).mp
  rw [← Escape.wk_subst]
  exact ProducerTest.observed _

-- The comparison exists even where its last inference cannot be replacement.
example (u : Parameters.Call (Coarse.code ℕ) [Addr])
    (a : Proven (u.site .none .none).left) (b : Proven (u.site .none .none).right) :
    Proven (u.site .none .none).equation ∧
      ¬ Step (specs ℕ) (HeapTypicality.effects ℕ) Proven .replace (u.site .none .none).equation :=
  ⟨ProducerTest.call u (ProducerTest.observed u.args) a b, Coarse.no_last u⟩

#check ProducerTest.callers_iff
#check ProducerTest.escaping_iff (N := ℕ)
#check ProducerTest.conservative_iff (N := ℕ)
```

```sh
mod=Silmaril.SSA.BasePreservation.ProducerTest.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
make check CHECK_TARGETS="+$mod"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/BasePreservation/ProducerTest/Thms.lean
[defs]: ../../../../Silmaril/SSA/BasePreservation/ProducerTest/Defs.lean
[code]: ../../../../Silmaril/SSA/BasePreservation/Parameters/Defs.lean
[forward]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProducerTest/Forward.lean
[caller]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProducerTest/Caller.lean
[alternative]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProducerTest/Alternative.lean
[reduction]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProducerTest/Reduction.lean
[compose]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProducerTest/Compose.lean
[statement]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProducerTest/Statement.lean
