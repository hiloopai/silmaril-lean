# Base S2 · Where the private address occurs

**Neel Krishnaswami**, *ssa-v2*, [notice][notice],
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.10 and 6.1,
`notes/lab-assertions-theory.md` and `notes/lab-assertions-proof.md` §1.3,
and `lean/SSA/Ref/{Replace,Sound}.lean`. The classification and proofs here are new.

**An old cell pointing to the private address is as useful for weakening
as returning the address.** The only obstruction to the [exit test][guard]
is an *isolated cell* and an extra visible name. This is exact for
the test. An [inline producer](inline-independence.md) separately
refutes unrestricted S2 with the original five contracts.

## Which inputs need the test?

| Hypotheses | [Public API in `SSA.BasePreservation.IsolatedCell`][api] |
| --- | --- |
| Finite standard heaps, infinite decidable names, one witness, `NoChoice Q` | [`detects_iff`, `separates_iff`][detect] classify every substitution. The test fails at an environment exactly when the substitution forgets a name there **and** some fresh output has an isolated cell. No code or derivation premise. |
| Any permitted output for a fresh witness | `hidden_iff` makes one output decisive. For a live witness, `visible_iff` characterizes the complement by occurrence in the result or as a pointer at a key in the old environment's support. |
| Typings at the ordinary and stronger exits | [`recover`][effect] keeps the stronger typing's mode and the ordinary typing's full grade. Only enabled inputs must pass the test. |
| [Confined ghost code][protected] and input names in scope | `typed` needs just the ordinary total typing and no isolated output on enabled inputs. `edited` preserves the original producer equation after any substitution passing these conditions. Use [`ProducerTest.call`][producer] for arbitrary typed callers. |
| Exact allocation from the empty heap, returning unit | [`allocation_live`, `allocation_blind`, `allocation_comparison`][example] exhibit failure of the test at **every** added address and a derivable weakened equation. |

The [heap argument][heap] compares two candidate witnesses by swapping
their names. Two parts of the same heap agree at a common key.
An incoming link from an old key would give two different pointers there.
Conversely, if deleting the private cell removes the address from
both the result and the heap, one heap can contain both copies.
A pointer from the cell to itself is allowed.

## Exact remaining implication

For `Ref.Der`, `Std.specs` with empty equation table and
`HeapTypicality.effects`, [`residual_iff`][reduction] reduces
weakening of **all four** judgments to the following question.

Take an inhabited [escaping producer][producer] with exact input and
unique output per witness. Give [one total nonblocking typing][protected]
on adding an address fresh for the old parameters. The exit witness in
that typing need only avoid the old parameters. Does the **equation**
with the weakened `RTm.specTm` follow on those inputs, with unrestricted
return and no caller or frame?

It suffices to consider two disjoint classes ([`Remaining`][defs]).

1. **Isolated on every enabled input.** No [typed edit][edits] of the
   producer passes `ProtectedNames.Check true` (no inhale and only
   observations with owned footprints).
2. **Visible on every enabled input.** No edit passes even
   `Check false` (allow inhales confined to names in scope).
   In particular an unbounded observation or inhale must remain.

The code tests skip parallel nodes, which have no syntax-directed
total rule. The reduction includes partial parallel inferences.
The [proof][reduction] splits the exact input by an equivariant assertion,
then restores the original exhale in the syntax before combining the equations.
The [counterexamples for weaker or additional contracts][protected]
concern different systems. [`InlineModel.isolated` and
`not_fresh`](inline-independence.md) give a counterexample in class 1
for the original system. The implication for class 2 is separate.

## Public client

```lean
import Silmaril.SSA.BasePreservation.IsolatedCell.Thms

open SSA SSA.Std SSA.Ref SSA.Nom SSA.BasePreservation Escape IsolatedCell

-- The linked address need not be in the return value.
example {Γ : Ctx sig} (p : Parameters.Code ℕ Γ) (γ : (model ℕ).env Γ)
    (a : (model ℕ).ty p.A) (w : Heap ℕ) (y b : ℕ) (hy : y ∉ supp γ)
    (h : w ∈ p.Q.sat ((γ, y), a)) (old : b ∈ supp γ) (link : w.val b = some (.name y)) :
    ¬ Hidden p.Q γ := by
  rw [hidden_iff p.uniquePost hy h, isolated_iff]
  exact fun k => k.2.2 b (fun e => hy (e ▸ old)) link

-- Allocate a cell with 7, leave it owned, return unit.
example (y : ℕ) :
    let p := allocateOnly ℕ 7
    ProducerTest.Escaping p ∧ Proven (ProtectedNames.trial p) ∧
      ¬ Detects p.Q (Subst.ofRen (Ren.wk (A := Addr))) ((), y) ∧
      Proven (ProducerTest.fresh p) :=
  ⟨allocation_live ℕ 7, allocation_trial ℕ 7, allocation_blind ℕ 7 y, allocation_comparison ℕ 7⟩

#check IsolatedCell.trial_edited
#check IsolatedCell.residual_iff (N := ℕ)
```

```sh
mod=Silmaril.SSA.BasePreservation.IsolatedCell.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
make check CHECK_TARGETS="+$mod"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/BasePreservation/IsolatedCell/Thms.lean
[defs]: ../../../../Silmaril/SSA/BasePreservation/IsolatedCell/Defs.lean
[detect]: ../../../../Silmaril/Proofs/SSA/BasePreservation/IsolatedCell/Detect.lean
[effect]: ../../../../Silmaril/Proofs/SSA/BasePreservation/IsolatedCell/Effect.lean
[heap]: ../../../../Silmaril/Proofs/SSA/BasePreservation/IsolatedCell/Heaps.lean
[reduction]: ../../../../Silmaril/Proofs/SSA/BasePreservation/IsolatedCell/Reduction.lean
[example]: ../../../../Silmaril/Proofs/SSA/BasePreservation/IsolatedCell/Allocation.lean
[guard]: base-exit-guard.md
[protected]: base-protected-names.md
[edits]: base-change-exits.md
[producer]: base-producer-test.md
