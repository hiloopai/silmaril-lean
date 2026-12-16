# Base S2 · One fresh location suffices

Neel Krishnaswami’s *ssa-v2*, [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md),
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.10 and 6.1 (S2–S3),
`notes/lab-assertions-theory.md` §1.3 and `lean/SSA/Ref/Sound.lean`.
These are new proofs about the fixed `Std.specs` and
`HeapTypicality.effects`, including the exact allocation contract,
empty equation table and one-name replacement rule.

**Every base derivation transports on inputs where the substitution
retains all visible names.** Other environments need not pass the
test. To decide unrestricted S2 for all four judgments and all sorts
it suffices to decide replacement equations on adding **one bare
location**, restricted to inputs where it is fresh for the old
environment. This settles the choice of sort left open by the
[slot test](base-endpoints.md). The universal equation test is still open.

| Syntactic claim | [API in `SSA.BasePreservation.AddressTest`][api] |
| --- | --- |
| S2–S3 for arbitrary derivations on the selected input | `point_reg`, `point_eq`, `point_lab`, `point_eqLab`. Strengthen the requested input or take a subtype rule on entries. Only inhabited inputs or entries must satisfy the support inclusion. The stoup is reindexed without restriction. |
| Use a proof with an unused argument of sort A | [`carry_reg`, `carry_eq`, `carry_lab`][witness]. On each enabled environment, some value of A must carry the extra names. No pure decoding function is required. |
| Individual judgment | [`slot_reg`, `slot_eq`, `slot_lab`][address] equate the slot and location tests. [`fresh_eq`, `fresh_reg`][fresh] discard the previously visible case given the original proof. Mode and grade are preserved. |
| Unrestricted S2 | [`single_address`, `core_iff`, `weakening_iff`, `failure`][reduction]. Equivalent to [`AddressComparisons`][defs]. Includes label equations without requiring a separate existential elimination rule for them. |

## The remaining test

Choose an inhabited [site](base-call-domain.md) whose exact input
always has a compatible caller frame and whose producer always lets
one private name escape. Give three proofs in the context extended
by one location. They are the **ordinary weakenings** of the total
nonblocking producer typing and the two partial caller typings.
`before` recovers the original equation. Prove `freshComparison`
by any rules. The added name need only avoid the original environment.
It may occur in the frame.

A counterexample must exclude **every** proof of this comparison.
An impossible producer typing at the stronger fresh exit is insufficient.
`failure` gives this fixed-sort test even if the original failing
judgment was a label equation with several new names. The extracted
site can differ from the original. The [earlier reduction](base-call-domain.md)
instead keeps premises that admit *all* substitutions, at a varying sort.

## Why the test composes

The [induction][rules] carries an empty frame enabled only at the
selected environments. Lifting the substitution cannot increase the
number of newly visible names. Both parallel threads can use the
same empty frame. It commutes with read-only invariants. At
[replacement][zero], restrict the producer input, use the local
support bound, then restore the exhale in the statement by an equation.
This proves the zero-name case. Existentially hiding an unused
location gives the one-name case at any region equation already
weakened by that sort. A second use of the induction handles nested
replacement, including in effect transfer.

No result here introduces [parallel congruence](base-par-beta.md).
The individual slot equivalence for label equations is not used or claimed.

## Public client

```lean
import Silmaril.SSA.BasePreservation.AddressTest.Thms
import Silmaril.SSA.BasePreservation.CallDomain.Test.Thms

open SSA SSA.Ref SSA.BaseStructure SSA.BasePreservation
open SSA.BasePreservation.Escape (Addr Proven)

-- Move an equation through a lock variable using just its location proof.
-- Even at the location, no proof can end in replacement.
example :
    let j := (CallDomain.Test.site ℕ).equation
    Proven (wk (.base .lck) j) ∧
      ¬ Step (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ) Proven .replace (wk Addr j) := by
  have h := AddressTest.slot_eq.mpr (CallDomain.Test.weaken (N := ℕ) Addr)
  exact ⟨Endpoints.base h .lck, CallDomain.Test.no_last⟩

#check AddressTest.point_eqLab
#check AddressTest.carry_reg
#check AddressTest.core_iff
#check AddressTest.weakening_iff (N := ℕ)
```

```sh
mod=Silmaril.SSA.BasePreservation.AddressTest.Thms
lake build --wfail +$mod +Silmaril.SSA.BasePreservation.CallDomain.Test.Thms
lake env leanchecker --fresh $mod
```

[api]: ../../../../../Silmaril/SSA/BasePreservation/AddressTest/Thms.lean
[defs]: ../../../../../Silmaril/SSA/BasePreservation/AddressTest/Defs.lean
[witness]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/AddressTest/Witness.lean
[rules]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/AddressTest/Rules.lean
[zero]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/AddressTest/Zero.lean
[address]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/AddressTest/Address.lean
[fresh]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/AddressTest/Fresh.lean
[reduction]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/AddressTest/Reduction.lean
