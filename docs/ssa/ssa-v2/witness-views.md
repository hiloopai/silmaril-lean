# Hiding a label witness by reversible observation

[**Neel Krishnaswami**][notice] designed *ssa-v2*, its refined calculus
and standard heap model, and proved soundness. This guide concerns the
[released base record equations][release]. The derivations, input
tests and examples in `SSA.WitnessViews` are independent Silmaril work.

**The existential label rule is derivable when every entry has a
reversible observation whose key the witness can expose.** The
premise proof may use any of the original rules. For inputs that fail
this test there is an exact reduction, which can leave every input in
place. Unrestricted finite derivability [remains open][status].

For [finite specialization and fresh cells](witness-elimination.md),
see the entry tests and the reduction for a fixed table of region equations.

## Which equation?

Use [`Silmaril.SSA.WitnessViews.Thms`][api]. The judgment is
`Der (specs N) (HeapTypicality.effects N)` in the [123-rule base
calculus][rules]. The [five contracts][contracts] cover read, write,
allocation, free and choice. The region axiom table is empty. Names
form an infinite type with decidable equality.

Given a derivation of `eqLab L.wk t.wk u.wk B` and `Entries B`,
`ex` derives `eqLab L t u B.ex`. The stoup, endpoints, record shape
and grades are preserved. Compare the [released failure test][single].
The [semantic equivalence][sem] and [partial endpoint typings][typed]
already hold. The task here is to construct a finite proof of the
label equation, including when intermediate labels use the witness.

## Which inputs?

Choose a key sort and an equivariant graph independently for each
arrow of the entry record. Let P(γ,y,x) describe the heaps admitted
at environment γ, witness y and argument x. Write H for `hidden P`,
the union over y. Let R(γ,z,x) describe heaps connecting x to key z.
[`HasView P`][defs] asks for three properties.

1. **Exposure.** For each heap in R(γ,z,x) some y admits that same
   heap in P(γ,y,x). Every name in z occurs in γ or y.
2. **Coverage.** Each heap in H(γ,x) extends a heap in some R(γ,z,x)
   by a disjoint, possibly empty frame.
3. **Agreement.** Compare any two admitted parts of a common heap at
   the same γ. At fixed z the arguments agree. At fixed x the keys
   agree. These are the two `Reads` tests on R and its [swap][swap].

There is no requirement to select a unique y. Key and witness sorts
can differ. Agreement is local to common heaps.

## What changes relative to the released tests?

- `Reads` abbreviates [`BaseRecordEquality.Recoverable`][recovery] on
  one arrow. In the standard model, `entries_of_recoverable` proves
  `Recoverable B.ex → Entries B` using a unit key. The converse fails
  at every grade on the inhabited tagged example below. `of_visible`
  also subsumes [coverage by visible footprints][visible] at an arrow,
  using the original argument as key.
- [Witness packets][packets] already handled some invisible,
  unrecoverable inputs. The two tests are **incomparable**.
  `Tagged.no_packet` excludes every packet sort on an input with
  a view. `packet_without_view` proves that the [released packet
  example][oldexample] has coverage but fails `Entries`.
- [Staged exchanges][exchange] can use a cell named in the original
  context. Both positive examples below exclude staging on the minimal
  hidden heaps. Here the key is visible **with the witness**, so the
  round trip need not end at an entry staged in the original context.
  This respects the [limits on retractions into staged entries][limits].
- [Proof-based hiding][cuts] checks outer label inferences. The new
  test concerns only the entry. It places no restrictions on label
  transitivity, stoup lets, loops, ghost code or replacement.

## How the derivation works

The sender observes z and the receiver observes x. Neither needs extra
owned heap. [`restore`][round] derives their round trip at the bare
stoup. At a named pair of values the observation law reduces the two
reads to jumps. Region existential elimination hides the key and
arrow η gives the identity.

[Stoup congruence][hide] wraps the **whole premise equation** with
the receiver. Its input at (γ,y,z) is the union over x of
R(γ,z,x) ∩ P(γ,y,x). Exposure now permits visible-name hiding.
Use the [existing cancellation theorem][cancel] and frame back to H.
Only the auxiliary handlers are rebuilt under binders. No unrestricted
weakening of a client equation is used.

## When observations disagree

Given the original one-arrow premise, `key_iff` requires only exposure
and coverage. It proves that the equation at H is derivable **if and
only if** it is derivable at `remainder R`.

Mark the graph footprints where compatible observations disagree in
either direction. At each **fixed γ and x**, retain the components of
`hidden R` containing such a mark. Two heaps are adjacent when both
can be parts of a common heap. This uses the [released component
construction][spread]. Agreement holds on the discarded components.
An [observable cover][cut] combines the two derivations, and framing
restores any larger inputs of H.

`remainder_empty_iff` characterizes the empty remainder by agreement.
`remainder_iff` uses P itself as graph and needs only the premise.
A different key can help even when this default choice fails.

To preserve the [released ambiguous-input test][basis], `retain P`
uses components at **fixed γ only**. This keeps both sides of an
ambiguity even when the arguments differ. `retain_iff` preserves and
reflects derivability. Restriction is idempotent and preserves the
four domain conditions of `AmbiguousFailure`. At the same context and
witness sort, `ambiguous_failure_iff` replaces that failure test by
`ClashFailure`, which adds `retain P = P`. The proof keeps the
terms and exit. `failure_iff` updates the existential branch of
`RecordBasis.all_failure_iff`, leaving the binary branch unchanged.

## Examples and limits

All [four domains][examples] have an empty environment and a location
witness. They are inhabited, have minimal hidden heaps and one witness
orbit at each input. Every witness misses an argument name, and every
hidden input has a compatible input with a different argument.

| Domain | Input | Checked result |
| --- | --- | --- |
| `Cycle.edge` | Two addresses point to each other. Either is the argument and the other is the witness. | `Cycle.discarded` removes every input. `Cycle.hide` accepts any premise. |
| `Tagged.domain` | The same link with a binary tag on the argument. Even the same witness and heap admit both tags. | `retain` keeps everything. A key carrying the partner address and the tag proves `Tagged.hide`. Recovery fails before and after hiding. |
| `Unlinked.loose` | A cell at y contains zero. The argument x differs from y. | `Unlinked.every_key` leaves the whole domain. Neither the heap nor the witness supplies x. |
| `Twins.pairInput` | Two distinct addresses point to a third, x. Either owned address can be the witness. | `Twins.every_key` leaves the whole domain. Each witness recovers x, but swapping the two fixes x and the heap. |

The last two results quantify over **every exposed covering graph**,
including graphs without agreement. [`irreducible`][bounds] combines
two obstructions. A functional observation can supply only names in
the environment, key and heap. On one witness orbit a functional key
must respect **every** witness's support. If two witnesses share no
names outside the environment, the key supplies no new name. When
the environment names no cell, a permuted copy of the heap can
coexist with the original while changing an argument name.

These are limits on the reduction. They do not establish
underivability of a client equation or settle the meet rule.

## A client that passes the witness to the exit

`Tagged.partner` equates two ghost observations on the tagged domain.
One checks the two-way link. The other only checks the outgoing cell.
The predicates differ on a single outgoing link. In
`Tagged.partner_premise`, the intermediate label `byWitness` jumps
with the free witness itself. The resulting equation has no free
witness.

This particular client can also be proved by the released
[`RecordDerivations.ex_record`][cuts] because lambda congruence,
symmetry and transitivity suffice above the region proofs. A first
projection of a pair with the stoup in its first slot already reduces
by `andBeta1`. The stronger result here is `Tagged.hide` for **any**
two labels and premise proof at this entry.

Save the following as `Client.lean`.

```lean
module
import Silmaril.SSA.WitnessViews.Examples.Thms

open SSA SSA.Ref SSA.Std SSA.RecordBasis SSA.RecordSaturation SSA.WitnessViews
open Cycle (Loc I)

example : Cycle.heap 0 1 ∈ Tagged.domain.sat (((), (1 : ℕ)), ((0 : ℕ), Sum.inl ())) :=
  Tagged.admitted

example (φ : Fx) :
    let B := LTyR.arr Tagged.Arg Tagged.domain φ
    Entries B ∧ ¬ BaseRecordEquality.Recoverable B ∧ ¬ BaseRecordEquality.Recoverable B.ex :=
  ⟨Tagged.hasView, Tagged.not_recoverable φ⟩

example : EqAt (.arr Loc .top .one) (view (WitnessPackets.swap Tagged.domain))
    (view Tagged.outward) (hidden Tagged.domain) :=
  Tagged.hide (Tagged.partner_premise.1.transLab Tagged.partner_premise.2)

variable {l : sig.LTy} {L : LTyR I [] l}
    {t u : RTm I [] l (.lab (.arr Tagged.Arg))}
    {v : RTm I [Loc] l (.lab (.arr Tagged.Arg))}

example (a : EqAt L.wk t.wk v Tagged.domain)
    (b : EqAt L.wk v u.wk Tagged.domain) : EqAt L t u (hidden Tagged.domain) :=
  Tagged.hide (a.transLab b)

example (φ : Fx) :
    let B := LTyR.arr Tagged.Arg Tagged.domain φ
    let C := LTyR.arr Loc WitnessPackets.Example.tagged φ
    Entries B ∧ ¬ WitnessPackets.Covered B ∧ WitnessPackets.Covered C ∧ ¬ Entries C :=
  ⟨Tagged.hasView, fun ⟨_, q, h⟩ => Tagged.no_packet q h, packet_without_view φ⟩

example {Z : sig.Ty} (R : Assn I [Loc, Z]) (h : Exposes R Twins.pairInput)
    (c : (hidden Twins.pairInput).Entails ((hidden R).star .top)) :
    remainder R = hidden Twins.pairInput :=
  Twins.every_key h c

#print axioms SSA.WitnessViews.ex
#print axioms SSA.WitnessViews.ambiguous_failure_iff
#print axioms SSA.WitnessViews.Tagged.partner
#print axioms SSA.WitnessViews.Twins.every_key
```

```sh
m=Silmaril.SSA.WitnessViews.Examples.Thms
lake build --wfail "+$m"
lake env lean -DwarningAsError=true -DautoImplicit=false Client.lean
lake env leanchecker --fresh "$m"
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[release]: release.md#base-19-record-equations
[status]: current.md#remaining-proof-questions
[single]: ../../../Silmaril/SSA/RecordSaturation/Single/Defs.lean
[sem]: ../../../Silmaril/SSA/RuleCorrespondence/Labels.lean
[typed]: ../../../Silmaril/SSA/BasePreservation/Endpoints/Thms.lean
[rules]: ../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean
[contracts]: ../../../Silmaril/SSA/Krishnaswami/Std/Specs/Defs.lean
[api]: ../../../Silmaril/SSA/WitnessViews/Thms.lean
[defs]: ../../../Silmaril/SSA/WitnessViews/Defs.lean
[swap]: ../../../Silmaril/SSA/WitnessPackets/Defs.lean
[recovery]: ../../../Silmaril/SSA/BaseRecordEquality/Argument/Thms.lean
[visible]: ../../../Silmaril/SSA/RecordSaturation/Names/Thms.lean
[packets]: ../../../Silmaril/SSA/WitnessPackets/Names/Thms.lean
[oldexample]: ../../../Silmaril/SSA/WitnessPackets/Examples.lean
[exchange]: ../../../Silmaril/SSA/EntryExchange/Thms.lean
[limits]: ../../../Silmaril/SSA/EntryRetractions/Thms.lean
[cuts]: ../../../Silmaril/SSA/RecordDerivations/Hide/Thms.lean
[round]: ../../../Silmaril/Proofs/SSA/WitnessViews/Round.lean
[hide]: ../../../Silmaril/Proofs/SSA/WitnessViews/Hiding.lean
[cancel]: ../../../Silmaril/SSA/BaseRecordEquality/Meet/Thms.lean
[spread]: ../../../Silmaril/SSA/RecordBasis/Defs.lean
[cut]: ../../../Silmaril/Proofs/SSA/WitnessViews/Residual.lean
[basis]: ../../../Silmaril/SSA/RecordBasis/Witness/Thms.lean
[examples]: ../../../Silmaril/SSA/WitnessViews/Examples/Thms.lean
[bounds]: ../../../Silmaril/Proofs/SSA/WitnessViews/Bounds.lean
