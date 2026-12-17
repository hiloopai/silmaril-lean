# Base S2 · Parameterized replacement

Neel Krishnaswami’s *ssa-v2*, [notice](../../../../NOTICES/KrishnaswamiSSA/README.md),
`80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/lab-assertions.md` §§4.10, 6.1 and
`notes/lab-assertions-theory.md` §1.3.

**Proposed rule change.** The [isolated-cell counterexample](inline-independence.md)
refutes the [pinned S2 law](base-escape.md) for the original heap contracts. This separate calculus
supports unrestricted syntactic weakening with the same contracts,
empty equation table, syntax, effects and semantic judgments.
It changes where the one-name replacement rule checks its producer.

| Proof obligation | [Public API][api] |
| --- | --- |
| The new inference is sound, including a continuation that uses extra caller values | `Call.agree`, `Checked.sound` |
| Every original rule and derivation remains available | `Checked.inference`, `Checked.of_base` |
| Weakening preserves every judgment, mode and grade | `Checked.weaken`, `Checked.substitute` |
| Replacement can remain the final inference after substitution | `last_subst`, `Last.checked`, `ghost_last` |
| Eliminate the new inference in the pinned system | `Call.base_of_producer`, `Call.base_of_avoids` give sufficient conditions. [`InlineModel.strict_extension`](inline-independence.md) rules out general elimination. |

## What gets checked

[`Code`][rules] records a producer, its input and output assertions
and a nonblocking effect over a parameter context Γ. Require an
exact input heap and a unique output heap and result per witness.
Prove the producer **total** at the exit with a witness fresh for Γ.

A `Call` supplies pure arguments from the caller context Δ. Its frame,
exit and continuation can use every variable in Δ, even one absent
from the arguments. Prove the implementation and the specification
statement **separately** in partial mode at the same caller precondition
and exit. `Checked.applyCode` then compares them. All three premises
are derivations, and each may itself use the rule.

The [agreement proof][agreement] uses Krishnaswami’s sound replacement
with the identity continuation in Γ. It transports agreement of the
two prefixes and appends the actual caller continuation in Δ. The
[syntactic proof][transport] composes the arguments when substituting
again. The original producer proof stays in Γ. Both caller proofs are
reindexed. Auxiliary equation instances in this induction are
eliminated using their proofs. The public calculus has no rule that
takes semantic validity as a substitute for a typing.

The [last-inference test][test] uses a closed empty-heap inhale and
temporary allocation. After adding a location, the original rule cannot
close the comparison in one step. The parameterized rule still can.
The pinned system [also proves the equation by another route](../../guides/ssa-base-structure.md#weakening-can-require-a-different-final-rule).
Consequently this test does not establish strict inclusion of judgments.
The proof includes the base parallel rule and leaves threaded calculi
and multi-name replacement unchanged.

## Public client

```lean
import Silmaril.SSA.BasePreservation.Parameters.Thms

open SSA SSA.Ref SSA.BaseStructure SSA.BasePreservation
open Escape Parameters

example {j : Site.J ℕ} (d : Proven j) (A : SSA.Std.sig.Ty) :
    Checked (wk A j) ∧ (wk A j).Valid :=
  let h := (Checked.of_base d).weaken A
  ⟨h, h.sound⟩

example :
    let j := wk Addr (Standard.ghostEquation ℕ)
    Checked j ∧ ¬ Step (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ) Proven .replace j := by
  obtain ⟨⟨h⟩, hn⟩ := ghost_last (N := ℕ)
  exact ⟨h.checked, hn⟩

#check Call.agree
#check Checked.applyCode
```

```sh
mod=Silmaril.SSA.BasePreservation.Parameters.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
```

[api]: ../../../../Silmaril/SSA/BasePreservation/Parameters/Thms.lean
[rules]: ../../../../Silmaril/SSA/BasePreservation/Parameters/Defs.lean
[agreement]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Parameters/Agreement.lean
[transport]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Parameters/Transport.lean
[test]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Parameters/Last.lean
