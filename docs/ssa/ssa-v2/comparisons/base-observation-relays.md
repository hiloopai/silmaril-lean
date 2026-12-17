# Base S2 and §1.9 · Passing observation witnesses to recursive labels

**[Neel Krishnaswami][notice]** wrote *ssa-v2*. These are new Silmaril
proofs for revision `80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/lab-assertions.md` §§4.10–11 and `notes/lab-assertions-theory.md`
and `notes/lab-assertions-proof.md` §§1.3, 1.9. They use the unchanged
[123 base rules][rules], the five [standard contracts][std], the empty
region axiom table and `HeapTypicality.effects`. Names form any infinite
type with decidable equality.

**A producer may return a private pointer even after freeing the cell
that contained it.** Passing an observation witness to a label lets
the proof track such pointers through recursive calls. This proves
more instances of the [one-address test][test] for weakening (S2)
and of both entry record equations. An [isolated cell](inline-independence.md) refutes unrestricted S2.

## Applying the results

Use [`SSA.BasePreservation.ObservationRelay`][api].
The producer has at most one input heap per environment and satisfies
`NoChoice` on its one-name output contract. Its [trial][protected]
adds one unused location fresh for the old parameters and supplies
a total, nonblocking typing. The output witness in this typing need
only avoid the *old* parameters. The desired [equation][producer]
compares the original program with its specification on the same
inputs, at an unrestricted exit.

| Result | What to supply |
| --- | --- |
| `fresh`, `trial_edited` | Any trial proof and `Ready` after `relay false`. Optionally start with a [typed edit][edits]. |
| `fresh_of_noInhale` | No inhale in the code and a trial proof omitting `opFresh`. No check on observation footprints or on the output witness. |
| `equation`, `edited` | A producer typing at the substituted exit and the corresponding code test. Use [`ProducerTest.call`][producer] for any frame and separately typed caller. |
| `Checked.substitute`, `Checked.weaken` | A derivation of any of the four judgments with a [local test][defs] at each replacement. Earlier `ProtectedNames.Supported` proofs can be reused directly. |
| `meet`, `ex` | Checked premise equations. Meet unions the two entry domains. Hiding requires the labels and stoup to omit the witness. Cuts can depend on the witness, and two proofs need not have matching cuts. |

[`relay`][defs] replaces each visited observation by a stoup binding.
The observation jumps to the bound label with its witness. That
label runs the old continuation. Unlike [the earlier pass][earlier],
it also visits existing labels and feedback bodies. Both passes leave
parallel nodes intact.

- `relay false` stops at allocation. `region` and `label` preserve
  the original typing, including mode and grades, and derive equality
  with the transformed term. All rules may occur in the input proof.
- `relay true` also visits allocation continuations. `region_through`
  and `label_through` require a proof omitting `opFresh`. To use this
  option at a replacement in `Checked`, give an additional proof of
  its producer typing omitting both `opFresh` and `replace`.
  `passes_of_noInhale` then handles any inhale-free producer.

[`Ready`][defs] checks the transformed code outside parallel nodes,
including **unchanged** allocation continuations. Each observation must
have a footprint using only names in scope (including its witness), or
end in a direct jump. With no inhale there are no output restrictions.
Otherwise each inhale must supply only names already in scope, in both
its value and its heap. In that case the postcondition must exclude
[isolated fresh cells][test] on enabled inputs.

## Why the argument works

1. [At the observation][ghosts], functionality bounds the witness
   using the actual input footprint. With an identity exit the jump
   and observation are read-only. Invariance preserves the actual
   heap, down to names in stored words, even if the offered footprint
   forgets them. The bound label can now change the heap.
2. [For each label][aligned], keep the structural congruences down to
   the region equation at each lambda. These proofs match in shape
   because they compare a term with its own transformation. Merge
   them at meets and [exchange binders and hide][hide] at existentials
   and loop variants. This proves the staging equations without
   invoking the general record laws.
3. [Retype][restore] the transformed producer with a witness fresh for
   the entire context. Use replacement there and transitivity at
   unrestricted exits to recover the original equation. Reconstruct
   nested replacements during substitution, then use
   [`BaseRuleRepair`][records] at each argument binder.

The [example][example] binds two blocks by a well-founded fix. One
passes a key to the other, which observes that the cell contains
*some* pointer, reads it, frees the cell and returns the pointer.
`Example.remaining` and `escaping` put it in the visible branch of
the old residual, even allowing earlier edits. The output heap is
empty, so the [allocated-key test][earlier] fails. The trial uses
`opFresh` in the caller. The observation is in the block definition
and can be transformed with `relay false`.

## Where reconstruction stops

To continue the proof at `opFresh`, one would like to lift the
continuation equation from **fresh replies only**. The premise of
base `congOp` ranges over the entire ordinary separated postcondition.
For [embedded real instructions][real], a proof can loosen the exits.
That step alone fails for a ghost observation.

In [`FreshReply`][guard], start with an old location in scope and an
empty heap. Allocate a zero and observe that the key is fresh and
the cell present. `fresh_reply` equates the continuation to its
transformation on fresh replies. The ordinary post allows the key to
equal the old location. There the observation has no admissible part.
`no_raw` excludes **every** comparison of this continuation on the
ordinary post, even a reflexive one with unrestricted exits. Yet
`whole` proves equality of the two allocations, by normalizing both
at the same exact one-name contract.

If the observation passes its witness to a lambda defined before the
instruction, [extract the block outside the instruction](observed-block.md).
This handles a fresh-only guard even when the observation forgets
the key of an isolated cell and the block changes the heap.

This leaves open a general way to stage below necessary fresh
allocations. Unconfined inhales and isolated outputs with inhales can
also escape the test. [Prefixing an unused generator][discard] closes
an equation, but opening it on a fresh input in the general case
would itself settle S2. The direct [single-entry existential test][single]
allows arbitrary witness-dependent cuts. The congruences kept in step 2
do not supply matching intermediate terms for that test. Neither
record law has been refuted here.

## Public client

Save as `Client.lean`.

```lean
module
import Silmaril.SSA.BasePreservation.ObservationRelay.Example.Thms

open SSA SSA.Ref SSA.Std SSA.BaseStructure SSA.BasePreservation
open Escape ObservationRelay

-- A recursive producer in the visible part of the old residual.
example :
    let p := Example.code ℕ
    IsolatedCell.Remaining p ∧ ProducerTest.Escaping p ∧ ¬ AllocationKeys.Allocated p.P p.Q ∧
      Proven (ProtectedNames.trial p) ∧ Proven (ProducerTest.fresh p) :=
  ⟨Example.remaining ℕ, Example.escaping ℕ, Example.unallocated ℕ, Example.trial ℕ,
    fresh (Example.ready ℕ) (Example.trial ℕ)⟩

variable {Γ : Ctx sig} {l k : sig.LTy} {L : LTyR (model ℕ) Γ l}
  {M U : LTyR (model ℕ) Γ k} {A : sig.Ty} {B : LTyR (model ℕ) (A :: Γ) k}
  {t u : RTm (model ℕ) Γ l (.lab k)}

example (p : Parameters.Code ℕ Γ) (h : Silmaril.SSA.SpawnLaws.NoInhale p.c)
    (d : On (specs ℕ) (HeapTypicality.effects ℕ) (fun r => r ≠ .opFresh)
      (ProtectedNames.trial p)) : Proven (ProducerTest.fresh p) :=
  fresh_of_noInhale (fun a => a rfl) h d

-- Insert one checked replacement, with no preliminary edit.
example (s : Site ℕ) (h : Ready (ProducerTest.code s) (relay false s.c))
    (c : Checked s.produce) (x : Checked s.left) (y : Checked s.right) : Checked s.equation :=
  .replace s (.inl ⟨s.c, .same _, h⟩) c x y

example (d : Checked (.eqLab L t u M)) (e : Checked (.eqLab L t u U)) :
    Proven (.eqLab L t u (M.meet U)) :=
  ObservationRelay.meet d e

example (d : Checked (.eqLab L.wk t.wk u.wk B)) :
    Proven (.eqLab L t u B.ex) :=
  ObservationRelay.ex d

#print axioms SSA.BasePreservation.ObservationRelay.Example.comparison
#print axioms SSA.BasePreservation.ObservationRelay.ex

-- The required continuation equation holds only on fresh replies.
example :
    let c := FreshReply.guard ℕ
    Proven (.eqReg (.arr .unit .top .one) c (relay true c) ((FreshReply.raw ℕ).and .fresh)) ∧
      ¬ Proven (.eqReg (.arr .unit .top .one) c (relay true c) (FreshReply.raw ℕ)) :=
  ⟨FreshReply.fresh_reply ℕ, FreshReply.no_raw ℕ⟩

#check FreshReply.whole ℕ
```

```sh
mod=Silmaril.SSA.BasePreservation.ObservationRelay.Example.Thms
lake build --wfail +$mod
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh $mod
make check CHECK_TARGETS="+$mod"
```

For a [transitive axiom audit](../checks.md#checking-a-silmaril-checkout),
use this same import. The allowed axioms are `propext`,
`Classical.choice` and `Quot.sound`.

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[rules]: ../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean
[std]: ../../../../Silmaril/SSA/Krishnaswami/Std/Specs/Defs.lean
[test]: base-isolated-cell.md#exact-remaining-implication
[api]: ../../../../Silmaril/SSA/BasePreservation/ObservationRelay/Thms.lean
[defs]: ../../../../Silmaril/SSA/BasePreservation/ObservationRelay/Defs.lean
[protected]: ../../../../Silmaril/SSA/BasePreservation/ProtectedNames/Defs.lean
[producer]: base-producer-test.md
[edits]: base-change-exits.md
[earlier]: stage-isolated-observations.md
[ghosts]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProtectedNames/Ghosts.lean
[aligned]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ObservationRelay/Labels.lean
[hide]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ObservationRelay/Hide.lean
[restore]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ObservationRelay/Producer.lean
[records]: ../../../../Silmaril/SSA/BaseRuleRepair/StandardRecords/Thms.lean
[example]: ../../../../Silmaril/SSA/BasePreservation/ObservationRelay/Example/Thms.lean
[guard]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ObservationRelay/Example/FreshReply.lean
[real]: ../../guides/ssa-sequential-exits.md#why-ordinary-action-congruence-is-insufficient
[discard]: base-discard-name.md
[single]: ../../../../Silmaril/SSA/RecordSaturation/README.md
