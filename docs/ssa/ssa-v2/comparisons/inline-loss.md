# Base S2 · Can an inline producer recover a private key at a later return?

**No total continuation can restore the one-name replacement premise
for the inline [observed block](observed-block.md).** This rules out
postponing the stronger exit until after an arbitrary typed label call.
The shifted region equation is semantically valid. The
[independence proof](inline-independence.md) uses the inversion here
to show that the equation is **underivable**.

[Neel Krishnaswami][notice] wrote *ssa-v2*, including the calculus,
standard heap and soundness theorem. See revision
`80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/lab-assertions.md` §§4.10, 6.1 (S2),
`notes/lab-assertions-{theory,proof}.md` §1.3 and
`lean/SSA/{Ref/{Replace,Sound},Std/Specs}.lean`.
The coupling and inversion arguments are new. The syntactic results
use the five standard contracts, empty equation table, infinite
decidable names and all 123 rules. The inversion permits any effect
algebra. The client uses `HeapTypicality.effects`.

## Two different uses of frames

| Claim | Public API in `SSA.BasePreservation.JointExits` |
| --- | --- |
| [Two runs][runs] on an input and its extension can return the same label and binders with the frame intact. | [`exits`][api] requires a finitely supported tree, (W1), local real actions, absence of faults and blocks on both heaps and absence of divergence on the smaller. It permits all ghost actions. The binders avoid any prescribed finite set. |
| Some real execution of a totally typed inline free loses the freed key, whatever follows it. | [`free_drops`][inline] uses [`avoids_key`][api] on the tail, adding the freed cell back as a hypothetical frame. `Drops.not_ro` excludes read-only invariance even after effect transfer. |
| [One run][frames] on the **same** heap gives two incompatible requirements on the owned output. | [`Cross.bind`][api] takes independent continuation triples at a common return value. One must be total, the other can be partial. Each preserves its own frame. One frame contains key `z`, the other omits it. Only the second owned output contains `z`. |
| No one-name replacement exit can accept both requirements at a visible parameter `z`. | [`no_cross`][api] uses `NoChoice`. Swapping two fresh witnesses fixes every parameter key, so both heaps agree on membership of `z`. |

## From a typing to the two requirements

At an [inline observation][defs] each possible witness leads immediately
to freeing `q`. For that **same witness**, any offered footprint missing
`z` can be extended by a cell at `z` and split again with `z` now in the
offered part. This is [`Offers`][overlap]. The actual full input must
omit `z`. Allocation and name generation before the observation need
the test only outside a finite set of replies.

[`Exposes.force`][inline] proves both a real loss of `q` and conflicting
ownership requirements at the exit of **any** total derivation.
The alternative heaps are obligations of the observation rule and need
not be executions of the producer. The [induction][proof] carries an
arbitrary ambient frame. At a stoup binding it uses the total label
triple on both ownerships. A meet can combine independently proved entry
domains, and a change of grade can use an unrelated equation. Neither
removes the two requirements. The head test survives substitution.

## Example and exact limit

Allocate a numbered cell, observe the old address and free it inline.
The guard accepts *some* numbered key fresh for the old parameters.
After adding parameter `z`, the guard still accepts `z` as that key.
The [client][example] proves the total nonblocking trial, and excludes
every total postcomposition at **any** one-name replacement exit,
including continuations that know `z`.

The spelling with a label call at the free has a [derivable
comparison](observed-block.md#why-the-proof-crosses-the-guard).
`inline_iff` reduces the inline comparison exactly to equality with
that spelling on the shifted inputs. Transitivity could use different
intermediate code. The inversion here excludes a typing premise.
The [interpretation of all equation rules](inline-independence.md#why-transitivity-cannot-help)
also rules out those intermediate proofs.

Save as `Client.lean`.

```lean
module
import Silmaril.SSA.BasePreservation.JointExits.Example.Thms

open SSA SSA.Ref SSA.Std SSA.BaseStructure SSA.BasePreservation
open Escape JointExits ObservedBlock.Example

example (k : ℕ) :
    Proven (ProtectedNames.trial (inlined ℕ k)) ∧
    (wk Addr (ProducerTest.equation (inlined ℕ k))).Valid :=
  ⟨inline_trial ℕ k, inline_valid ℕ k⟩

-- The new continuation may return any type, including the address itself.
example (A : sig.Ty) (t : RTm (model ℕ) (Addr :: Params) (.arr A) (.lab (.arr .unit)))
    (Q : Assn (model ℕ) (A :: Addr :: Addr :: Params)) (u : NoChoice Q) (ε : Fx) :
    ¬ Proven (.reg .tot (.arr A (Standard.freshExit Q) .one)
       (.slet t (inlined ℕ 7).c.wk) ((input ℕ).wk.and .fresh) ε) :=
  cannot_normalize 7 t u ε

#check inline_iff ℕ 7
#print axioms SSA.BasePreservation.JointExits.Exposes.force
```

```sh
mod=Silmaril.SSA.BasePreservation.JointExits.Example.Thms
lake build --wfail +$mod
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh $mod
make check CHECK_TARGETS="+$mod"
```

Use the same import for the [transitive axiom audit](../checks.md#checking-a-silmaril-checkout).

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[overlap]: ../../../../Silmaril/SSA/BasePreservation/JointExits/Defs.lean
[api]: ../../../../Silmaril/SSA/BasePreservation/JointExits/Thms.lean
[defs]: ../../../../Silmaril/SSA/BasePreservation/JointExits/Inline/Defs.lean
[inline]: ../../../../Silmaril/SSA/BasePreservation/JointExits/Inline/Thms.lean
[example]: ../../../../Silmaril/SSA/BasePreservation/JointExits/Example/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/BasePreservation/JointExits/Prefix.lean
[runs]: ../../../../Silmaril/Proofs/SSA/BasePreservation/JointExits/Runs.lean
[frames]: ../../../../Silmaril/Proofs/SSA/BasePreservation/JointExits/Frames.lean
