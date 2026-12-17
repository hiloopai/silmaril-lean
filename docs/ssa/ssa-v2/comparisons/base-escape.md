# Base S2 · Does a private name escape?

Neel Krishnaswami’s *ssa-v2*, [notice](../../../../NOTICES/KrishnaswamiSSA/README.md),
`80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.10, 6.1 and
`notes/lab-assertions-theory.md` §1.3. S2 claims preservation of every
judgment when extending the value context. These new proofs use the
**one-name** replacement rule and its two endpoint typings in the pinned
`lean/SSA/Ref/Sound.lean`. The note also discusses vectors of names.

## Which freshness promise survives?

Take the original five contracts and empty equation table of `Std.specs`,
with `HeapTypicality.effects`. A [`Site`][defs] records the replacement
data, including the unique input heap, heap and result uniqueness per
witness (`NoChoice`), and a nonblocking grade. The producer and both
endpoint typings are separate premises.

| Question | New evidence in [`SSA.BasePreservation.Escape`][api] |
| --- | --- |
| Does reindexing commute with forming the fresh exit? | **Exactly when** `¬ Collision Q σ` (`commute_iff`). The new promise always implies the old one (`target_subset`). One added location detects every escape allowed by the relation (`hidden_iff`). |
| Does the producer meet the new promise semantically? | **Yes, without restricting the derivation.** `Site.framed_exit` includes every compatible frame. `Site.valid_target` keeps totality and the entire grade. |
| Can we keep the last inference? | `Site.retype` needs the transported producer typing and no collision. `Site.reapply` works even with a collision if the stronger typing is recovered at any nonblocking grade. [Sometimes this typing is impossible](../../guides/ssa-base-structure.md#weakening-can-require-a-different-final-rule). |
| Can we keep the judgment? | `Covered.weaken` and `Covered.substitute` allow arbitrary nested rules when each replacement has a hidden witness or a previous `Standard.Producer` certificate. A hidden witness imposes **no** code, mode or effect-rule exclusions. |
| Unrestricted syntactic S2 | **[False for these contracts](inline-independence.md).** `weakening_iff` and `obstruction_of_failure` reduce failure anywhere to one precisely specified failing region equation. The [imprecise allocation example](../../guides/ssa-base-structure.md#counterexample-to-general-weakening-13) changes a contract. |

An assertion can admit a value or heap mentioning a newly visible name.
Uniqueness forces that name to be the old witness. It is now forbidden.
Conversely, without such a collision, a swap can move the witness away.
On an **actual run**, nonblocking bounds the support of the result and
owned heap by the old context, initial owned heap and generated names.
Exactness puts the initial heap’s support in the old context. The
[framed proof][names] chooses bound names away from the new context
and the frame, and uses cancellation to identify the owned heap.

## The remaining case

The [reduction][reduction] allows all 123 base rules, including parallel
composition. A counterexample at any judgment would yield an
`Obstruction`. At that site all three premises already transport
under **every substitution**. The postcondition collides. No total
nonblocking typing of the producer at the stronger exit exists, and
there is no `Standard.Producer` certificate. Crucially, the weakened
equation must fail by **every** derivation. The site and added sort
can differ from those in the initial failure.

[One unused product variable][tuple] suffices to carry the support of an
entire target environment. Substituting the actual tuple for it permits
arbitrary simultaneous substitution using the existing support-preserving
theorem. The reduction uses an auxiliary schema only for equations with
proved instances. Every use is eliminated before returning a base proof.

## An escaping producer that needs both rules

[`Test.issue`][test] empties a singleton heap using the
[S7 round trip](base-invariant.md), then generates and returns a
fresh address. `exit_at` requires both freshness and the empty heap.
The postcondition collides when adding a location. Nevertheless,
`target_total` retypes the producer in the entire new context and
`replacement_subst` rederives the equation at the original transported
exit. The [proof][issue] uses the actual substituted input address.

The [necessity proofs][need] rule out alternative derivations.
`needs_invariance` works in either mode at any grade. Generating a
name leaves the heap unchanged, so the inner program still has to
establish emptiness. `needs_transfer` excludes nonblocking without
`eqEffectReg` even at arbitrary exits, specifications and effects.
The example is sequential. No lifting of threaded judgments is claimed.

## Public client

```lean
import Silmaril.SSA.BasePreservation.Escape.Test.Thms

open SSA SSA.Ref SSA.BaseStructure SSA.BasePreservation.Escape

example :
    let j := Test.equation ℕ (Γ := [])
    Proven j ∧ Proven (wk Addr j) :=
  ⟨Test.replacement, Test.replacement_wk Addr⟩

example (γ : (SSA.Std.model ℕ).env [Addr]) :
    let S := SSA.Std.specs ℕ
    let E := HeapTypicality.effects ℕ
    let j : Site.J ℕ := .reg .tot (Test.exit ℕ) (Test.issue ℕ (Γ := []))
      (SSA.BasePreservation.Invariant.cell ℕ) Fx.detNb
    Proven j ∧ ¬ On S E Standard.NoInv j ∧ ¬ On S E (· ≠ .eqEffectReg) j :=
  ⟨Test.total, Test.needs_invariance γ .tot Fx.detNb,
    Test.needs_transfer (E := HeapTypicality.effects ℕ) γ .tot Fx.detNb trivial⟩

#check Site.valid_target
#check Covered.weaken
#check weakening_iff
```

```sh
mod=Silmaril.SSA.BasePreservation.Escape.Test.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
```

[defs]: ../../../../Silmaril/SSA/BasePreservation/Escape/Defs.lean
[api]: ../../../../Silmaril/SSA/BasePreservation/Escape/Thms.lean
[test]: ../../../../Silmaril/SSA/BasePreservation/Escape/Test/Thms.lean
[names]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Escape/Names.lean
[tuple]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Escape/Tuple.lean
[reduction]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Escape/Reduction.lean
[issue]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Escape/Test/Issue.lean
[need]: ../../../../Silmaril/Proofs/SSA/BasePreservation/Escape/Test/Need.lean
