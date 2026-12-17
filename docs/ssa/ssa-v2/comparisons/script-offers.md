# When can a marked source run supply the next loop test?

**It suffices that the names exposed by the projected test support the
source loop that resumes at feedback.** The input to that loop may
still contain private names. The test includes the rest of the run,
so every coherent reply leaves a pool in which a marked source run
can continue. This works with live children and a changed table.

**Neel Krishnaswami** proposed replacing rounds in order against
scripts of the remaining run in [*ssa-v2*][notice],
`notes/concurrent/refinement.md` §4.15, “Unif at the pool” (T1–T5)
at `8f748f171b5da6d8445bcfbf3fd90d1a9a075193`. His third reading at
`6c4d10a5469c7167da77163bcb62081540d55578` discusses disclosure,
the fit of the remaining threads and fresh names. The SC machine,
heap, order on runs, gate and [D4 renaming theorem][rename] are his.
The support criterion and proofs below are independent Silmaril work
(2026-12-17). They use the existing [pool scripts][scripts],
[named cursors][cursors] and [T5 plan][limit].

## What must be proved about the source?

Take the standard [body square][square] with source body `c`, target
body `d`, projection `τ`, invariant `J` and fixed parameters `sc`.
At a known, fitting target entry, the **shadow** replaces the root
`d† (τ x)` by `c† x` at the same part. Every other thread, the
table, tokens, outbox and observer state stay in place.
[`Pending`][plan-defs] means the target pool is sound and the shadow
admits infinitely many outside marks.

[`Contacts`][plan-defs] asks for **one** actual source batch run at
each pending entry of the observer. If it collects feedback, there
must be an earlier outside mark, and the names seen by the projected
cursor just after collection must support `c† x'`, the source tree
installed for the returned input. There is no obligation to exhibit a
target play or predict which children it leaves. An endless batch
without feedback qualifies automatically.

| Sufficient evidence | What it buys |
| --- | --- |
| A sound source shadow with infinitely many marks | [`extract`][batch] records a batch at any depth with new scheduler names confined to a chosen infinite set. |
| The square and a pending entry | [`extract_delayed`][delayed] gives such runs **at every sufficiently large depth**, with feedback strictly after an outside mark. The threshold works for every choice of infinite set. Exposure remains to be checked. |
| Exposure on delayed, bounded runs at arbitrarily large depths | [`contacts_of_late`][plan] gives `Contacts`. The infinite set can depend on the site and depth. |
| All input names have been made or revealed to the cursor by collection, or were known initially | [`Batch.exposed_of_input`][visibility] gives exposure on this trace. Names in the scheduler’s learnt set alone do not count. |
| For every `(x, p) ∈ J`, the set `sc ∪ supp (τ x) ∪ supp p` supports `c† x` | [`contacts_of_support`][plan] works in every observer. The input can contain names outside this set. |

The [equation API][equation] gives the marked part of (O) for one
observer via `Contacts.same_image`. With contacts in every observer,
`equation` gives the standard equality on runs, with all five
observations and the square’s original exit post. The other
observations and the reverse comparison come from the existing
[feedback result][limit]. The entry still needs `sc ⊆ D`, input
support in `D` and membership in `Machine.namesPost J D`.

Three small headers expose existing Silmaril proofs without changing
their owners. [`infinite_sequence`][sequence] enumerates the moves,
[`Square.onStarts`][starts] restricts the square to parts admitting
a fitting start, and [`RunSquare.ready`][ready] applies the gate.
The current entry supplies the start locally.

## Why the suffix fits

1. [Record][trace] the source with its continuation running among the
   peers. Selected steps can take arbitrarily long finite stretches.
   Every move of this resumption environment becomes a line.
   Its Boolean mark is retained, so unmarked peer steps and feedback
   cannot masquerade as outside progress. [Projection][project] maps
   results by `id + τ` and preserves every pass, including both fits
   and the scheduler update.
2. [Validity of the open batch][contact] identifies the root and the
   **actual** invariant input at feedback. This collection is unique.
   The id stays reserved after leaving the selected pool. Every other
   [line][backing] can be read with the target continuation.
3. [`Batch.exposed_iff`][visibility] characterizes support of the
   entire original peer sequence by the successive projected name
   sets. In particular, the frames and labels are visible. One
   `Query.reply` supplies a coherent play of the entire word.
   Adjacent permutations agree on the current cursor, hence on the
   peers. The [mixed suffix][suffix] uses those peers with the actual
   cores of the reply. One finite permutation for the whole run is
   unnecessary.
4. At the [cut][cut], undo the root collection and reconstruct the
   whole pool. [`landing_child`][landing] identifies each surviving
   selected child with its tree bound to the target continuation,
   its part and its optional token. Replacing only the parent by the
   renamed source tree gives a shadow with a marked run. The next
   reservation is exactly the reply’s knowledge after collection
   union the support of the renamed source input. Krishnaswami’s
   `more_sim` justifies reserving those extra private names.
5. [`Batch.advance`][plan] either reads forever or advances with
   a marked cut and another pending entry. Target soundness follows
   along the reachable prefix. `Contacts.plan` repeats this argument
   with the new pool at each cut.

## Boundary of the result

The exact support test above concerns replay of the **original peers**
using cursor agreement. It is not a necessary condition for all possible
offers. A private name still needed by the continued tree and absent
from the projected cursor is outside this proof. It does not construct
stand-ins, alter hidden table entries, or derive exposure from (E2).
See the [disclosure counterexample][disclosure] and the
[receipt conditions][receipt].

At `1d6c8bd434038c55485d537832a945dc6a7d673c` Krishnaswami separately
records finite histories in `lean/SSA/SC/Thread/PoolScript.lean`.
His `SHist`, `Env.script` and `Script.replay`, and the
`LeR.given_apart` result with initial support exclusions, appear in
§4.15, “Unif: in Lean”. The tests here retain Silmaril’s
`PoolScripts.Pass` and `Play`. The additional exposure premise is
local to this proof.

The sixth pass at `f8ab18d15403a6456758b9c69c5b62401c00c94d`
distinguishes the forgotten input names at collection from the
subsequent problems of joining parts (R1), reconciling tables (R2)
and controlling disclosure across rounds (R3). The bound here can
leave an infinite complement as requested in (S0). Our recording
keeps move boundaries and finite step witnesses for **one batch**
at a time. It gives no global assignment of threads to rounds.
Under exposure, full parts and table moves already work without
inserting records. The criterion concerns `PoolScripts` peer
support and makes no necessity claim about Krishnaswami’s
`Script.Ok`. The general (S0)–(S4) construction and unrestricted
uniformity remain outside the theorem.

## Try the public API

Import [`Silmaril.SSA.ScriptOffers.Thms`][api]. Generic recording and
projection are in `SSA.ScriptOffers`. Heap tests are in
`SSA.Designated.SC.Std.ScriptOffers`.

```lean
module

import Silmaril.SSA.ScriptOffers.Thms

namespace SSA.Designated.SC.Std

open ScriptLimit Nom Pool
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped ProdAlg

example {A X Y Z : Type} [DecidableEq A] [Infinite A]
    [Nominal A X] [Nominal A Y] [Nominal A Z]
    {sc D : Finset A} {J : Set (X × Owned A)}
    {Q : Set (Y × Owned A)} {J' : Set (Z × Owned A)}
    {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}
    (sq : Square (poolEqRuns A) Q J J' sc c d τ)
    (hc : ∀ x p, (x, p) ∈ J →
      Supports (↑(sc ∪ supp (τ x) ∪ supp p) : Set A) (Tree.dagger c x))
    {x : X} {p : Owned A} (base : sc ⊆ D) (hx : supp x ⊆ D)
    (hm : (x, p) ∈ Machine.namesPost J D) :
    (poolEqRuns A).Rel (Machine.namesPost Q) (fun _ => ∅) D
      (Tree.dagger c x) (Tree.dagger d (τ x)) p :=
  ScriptOffers.equation_of_support sq hc base hx hm

end SSA.Designated.SC.Std
```

The [disclosure and child clients][client] use the dynamic test. In the
[detached-child client][detached], the parent forgets an id and there
is no eventual joined-batch hypothesis. At the same launch a one-line
test permits a reply that blocks every plan, while every sufficiently
deep batch has an infinite test with at least one reply and **all**
replies compatible. This comparison does not prescribe the earlier
one-line history as a prefix. At reachable sites the plan distinguishes
a serving child from a counting child with the very same parent.

```sh
m=Silmaril.SSA.ScriptOffers.Thms
e=Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Example.Thms
make check CHECK_TARGETS="+$m +$e +Silmaril.SSA.NamedRunScripts.Thms +Silmaril.SSA.PoolScripts.Standard.Thms"
for f in Client Detached; do
  lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/script-offers/$f.lean
done
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/ssa/script-offers/Audit.lean
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

The [audit][audit] checks unique public owners, same-topic proof
imports and the transitive axioms of all local constants.

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[rename]: ../krishnaswami-rename-run.md
[scripts]: pool-scripts.md
[cursors]: named-run-scripts.md
[limit]: feedback-mark-limit.md
[disclosure]: ../../guides/ssa-round-disclosure.md
[receipt]: ../../guides/ssa-round-receipt.md
[square]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Uniformity/Defs.lean
[api]: ../../../../Silmaril/SSA/ScriptOffers/Thms.lean
[plan-defs]: ../../../../Silmaril/SSA/ScriptOffers/Plan/Defs.lean
[trace]: ../../../../Silmaril/SSA/ScriptOffers/Trace/Thms.lean
[project]: ../../../../Silmaril/SSA/ScriptOffers/Project/Thms.lean
[batch]: ../../../../Silmaril/SSA/ScriptOffers/Batch/Thms.lean
[delayed]: ../../../../Silmaril/SSA/ScriptOffers/Delayed/Thms.lean
[contact]: ../../../../Silmaril/SSA/ScriptOffers/Contact/Thms.lean
[backing]: ../../../../Silmaril/SSA/ScriptOffers/Backing/Thms.lean
[visibility]: ../../../../Silmaril/SSA/ScriptOffers/Visibility/Thms.lean
[suffix]: ../../../../Silmaril/SSA/ScriptOffers/Suffix/Thms.lean
[landing]: ../../../../Silmaril/SSA/ScriptOffers/Landing/Thms.lean
[cut]: ../../../../Silmaril/SSA/ScriptOffers/Continue/Thms.lean
[plan]: ../../../../Silmaril/SSA/ScriptOffers/Plan/Thms.lean
[equation]: ../../../../Silmaril/SSA/ScriptOffers/Equation/Thms.lean
[client]: ../../../../tests/ssa/script-offers/Client.lean
[detached]: ../../../../tests/ssa/script-offers/Detached.lean
[audit]: ../../../../tests/ssa/script-offers/Audit.lean
[sequence]: ../../../../Silmaril/SSA/PoolScripts/Sequence/Thms.lean
[starts]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Uniformity/Restriction/Thms.lean
[ready]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Contact/Round/Thms.lean
