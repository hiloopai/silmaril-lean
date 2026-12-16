# Base S7 · Expanding a label binding

Neel Krishnaswami’s *ssa-v2*, `notes/lab-assertions.md` §6.1
and `notes/lab-assertions-theory.md` §§1.6, 1.8, 8.3, at
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md).
These new proofs implement and qualify the suggested meet construction
in the pinned `Ref.Der`. See [contextual contraction](base-contextual-beta.md)
for the opposite direction.

## Recovering a binding from its uses

Given a typing of `b.ssubst t`, can we type `.slet t b`?
The API is in `SSA.BasePreservation.Expansion`. It uses the standard
model and `HeapTypicality.effects`, with arbitrary contracts and
equation tables except where indicated.

| Scope | Result and proof |
| --- | --- |
| One common entry for all occurrences of `t` | [`factor_reg`, `factor_lab`][root] take a `Standard.NoInv` typing of the substitution. They construct **two regular typings**, of the label and receiver, with one intermediate label type. The receiver retains its mode and assertions but loses its effect guarantees. |
| Raw meet projection | **False in general.** `mixed_meet` uses identical inhabited preconditions with different effects. The meet promises only guarantees common to both. |
| Root stoup β, right to left | **Repaired.** `expand_reg` and `expand_lab` use the factored typings to derive β equality and restore the exact effect by transfer. Both modes work. `NoInv` excludes only read-only invariance. |
| Disjoint expansions below binders | [`Extract`][pass] records the positions and syntax. `Extract.contract` exhibits the reverse contraction. `Extract.reg` and `lab` keep the grade of a `Regular` source. Partial mode has no position restriction. Total mode requires preservation of an immediate inhale below new or exhale. The two threads of `par` stay fixed. `loose_reg` and `loose_lab` allow `NoInv` if grades may be forgotten. |
| Embedded expanded code, original `Std.specs` | [`Extract.at_mode`, `real_reg`, `real_lab`][real] remove the adjacency restriction and restore the exact mode and effects from a `NoInv` typing, using `Contract.reflect` and sequential S8. Together with `Contract.real_reg` and `real_lab`, this gives both directions, each from its own restricted source proof. |

The [factorization proof][proof] retains the typing of each occurrence
after effect erasure. Across a value binder it closes the entry
existentially. Inside the binder the actual variable witnesses the
existential. At two branches it takes the meet of the closed entries.
After erasure this meet subtypes to both. Even an unused label gets
a typing, including a recursive label at an impossible entry.
Stoup substitution stops at a rebound stoup. The construction keeps
the separate derivation of that body.

## Two different obstructions

* **Stoup expansion in total mode.** [`Limits.no_total`][limits]
  splits a fresh allocation by inserting an identity binding between
  `new` and `inhale`. The client below recovers partial typing
  automatically. Total expansion must preserve the compound rule or
  supply another proof of availability.
* **Value-let expansion even in partial mode.** [`Value.under_let`,
  `reduced_total`, `no_typing`][value] expand a value let below
  another let. Both programs supply the left bit. With a variable
  in the observation, the typing rule checks functionality for
  **every** environment. At the right bit both results are possible
  beside the empty heap (`functional_iff`). No mode, effect algebra,
  grade, exit or inhabited precondition types the expansion. This
  adapts the [concurrent side-condition test][conc] to base derivations.

The positive contextual results produce ordinary derivations.
They do not certify the premise for a second pass. General stoup
expansion using `roInv` remains open. The partial counterexample
concerns value substitution.

## Public client

```lean
import Silmaril.SSA.BasePreservation.Expansion.Embedded.Thms
import Silmaril.SSA.BasePreservation.Expansion.Value.Thms
import Silmaril.SSA.BasePreservation.Limits.Thms

open SSA SSA.Ref SSA.BaseStructure SSA.BasePreservation SSA.BasePreservation.Expansion

example :
    Der (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ)
      (.reg .part (Limits.finish ℕ) (Limits.separated ℕ) .emp (Fx.detNb.both (Fx.none.both Fx.one))) := by
  have e : Extract .part (Limits.adjacent ℕ) (Limits.separated ℕ) :=
    .new (fun h => by cases h) (.bind .stoup (Limits.takeCell ℕ) rfl)
  exact e.reg (Mode.Below.part _) (Limits.adjacent_total ℕ)

example (ε : Fx) :
    ¬ Der (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ)
      (.reg .part (.arr .unit .top .one) (Value.expanded ℕ) .emp ε) :=
  Value.no_typing ℕ (E := HeapTypicality.effects ℕ) .part _ .emp ⟨PUnit.unit, SepAlg.emp, rfl⟩ ε

#check expand_reg
#check Extract.real_lab
```

```sh
for part in Expansion.Embedded Expansion.Value Limits; do
  mod=Silmaril.SSA.BasePreservation.$part.Thms
  lake build --wfail +$mod
  lake env leanchecker --fresh $mod
done
```

[root]: ../../../../../Silmaril/SSA/BasePreservation/Expansion/Thms.lean
[pass]: ../../../../../Silmaril/SSA/BasePreservation/Expansion/Defs.lean
[real]: ../../../../../Silmaril/SSA/BasePreservation/Expansion/Embedded/Thms.lean
[value]: ../../../../../Silmaril/SSA/BasePreservation/Expansion/Value/Thms.lean
[proof]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Expansion/Factor.lean
[limits]: ../../../../../Silmaril/SSA/BasePreservation/Limits/Thms.lean
[conc]: ../../../../../Silmaril/SSA/ConcurrentSyntax/Thms.lean
