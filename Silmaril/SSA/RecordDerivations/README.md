# Deriving the refined SSA record equations

[**Neel Krishnaswami**](../../../NOTICES/KrishnaswamiSSA/README.md)
designed *ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
In `notes/lab-assertions.md` §§4.1 and 4.11 and
`notes/lab-assertions-theory.md` §1.9 he gives the meet and existential
rules for label equations. The argument in `notes/lab-assertions-proof.md`
§1.9 uses a jump under an extra binder. These are **new Silmaril proofs**
of cases of the two final rules by induction on label inferences.

**Neither unrestricted rule is settled here.** We can hide a witness through
every loop inference. We can also combine unrelated proofs of a record
equation, including proofs with different intermediate labels. The precise
restrictions below concern the derivations. The programs can have recursive
calls, choice, parallel and ghost code. There is no termination, name
visibility or heap compatibility test on the clients.

## Which proof can I use?

In namespace `SSA.RecordDerivations`, `Proven` uses Krishnaswami's
[123 rules][rules], [five standard contracts][specs], empty equation
table and `HeapTypicality.effects`. The name type is infinite with
decidable equality. The assertions are arbitrary equivariant predicates.
The equations imply the two [partial typings][endpoints] at the stated
assertions with entry grades erased. The conclusions preserve the
original terms, record structure and specified grades.

Follow an equation proof from the root. Check only label equations.
**Stop at every typing and region equation**, including the body of
lambda congruence. All rules, even label transitivity and replacement,
are allowed throughout the proofs at those leaves.

| API | Check on the outer label inferences | Conclusion |
| --- | --- | --- |
| [`meet`, `join`][api] | `Outer Direct` on each proof. Exclude `transLab`, `fixUnique`, `fixSim`. | Meet the entry records. `join` also meets two different stoups. |
| [`meet_record`, `join_record`][api] | `Outer RecordRule` on each proof. Allow arbitrary cuts, products, projections, arrow η, lambda congruence and structural rules. Exclude the two stoup-let and six fix inferences listed in [`RecordRule`][defs]. | Same conclusions. Cuts need not match. |
| [`ex`, `hide`][hide] | [`Scoped`][scope]. Every rule is allowed. At label transitivity the middle term must omit the witness, **unless** the subderivation there uses only `RecordRule` on its outer paths. | Hide the witness in the entry. `ex` keeps the original stoup. `hide` also hides a witness-dependent stoup. |
| [`ex_outer`, `ex_record`][hide] | `Outer NoCut` or `Outer RecordRule`, respectively. | Neither needs any test on intermediate terms. |
| [`reflect_record`][point] | `Outer RecordRule` equating two lambdas. | Derive the equation of their bodies at the original precondition and weakened stoup. |

A cut means a use of label transitivity. An omitted variable means the
term is in the image of `RTm.wk`, including the predicates in ghost
instructions. Entry and exit refinements and loop ranks may depend on
the witness. Empty witness sorts are allowed.

[`Outer`][defs] and [`Scoped`][scope] use the one-step rules generated
from `Ref.Der`. Their `derive` theorems return original derivations.
Use `Outer.step` to build a checked label inference and `Outer.of_on`
to use a global rule restriction. Use `Scoped.record` to insert a
record comparison with arbitrary intermediate labels anywhere in a
scoped proof. The final judgements are in `Ref.Der`.

## How the inductions work

**Independent proofs.** Meet takes the union of admitted inputs at each
arrow. [Normalize][normal] moves symmetry and structural rules past
congruences. Keep the actual equation and a bound by the original
domain extended with arbitrary frames. A β, η, naturality or diagonal
law can be reapplied wherever both endpoints type. Otherwise the
endpoints determine which congruences to [combine][merge]. Meeting
both stoups and entries lets recursive congruence and stoup composition
use different internal interfaces in the two proofs.
[`RecordSaturation.of_framed`][sat] restores the target interface.

**Transitivity.** [The syntactic relation][logical] projects products
and cancels projection β redexes. At an arrow, identical normalized
handlers need no comparison under a binder. Otherwise compare their
regions at permissive exits, using the actual body for a lambda and a
jump for an opaque handler. This disjunction composes through arbitrary
middle terms. Arrow η supplies a typing of the expanded lambda. Its
body can therefore be [normalized at the jump][call] even through
read-only invariance. Region disjunction or existential hiding combines
the comparisons. [Reassembly][reassemble] uses both endpoint typings
and restores the original record. Reflexivity never has to supply a
typing of a shifted opaque handler.

**Hiding.** The [induction][descend] hides the stoup and entry together.
At a lambda it exchanges the argument and witness, preserving support.
At a frame it uses the original endpoint typings and frame saturation.
At loop uniqueness it [hides below the rank][rank]. Existential
quantification commutes with both the lower-rank assertion and hiding
the rank. Stoup β, unfolding, naturality and diagonal descend by
recovering the syntactic operands of each law.

At simulation the right endpoint substitutes an auxiliary loop into
a total mediator. Substitution preserves all data dependencies of the
mediator. Why must the loop itself omit the witness? On any admitted
input the mediator has [an exit][simulation]. This gives an occurrence
of the substituted loop under **inhabited** binders. [Removing those
binders][images] recovers the preimage of the whole loop, including
ghost predicates, without needing closed values of the binder sorts.
See [`omits_ssubst`][hide]. If no input is admitted, region bottom
and record η suffice. Only the mediator needs totality, already a
premise of Krishnaswami's simulation rule.

## Where the pointwise proof stops

[`pointwise_delay_iff`][point] shows that extending this pointwise
argument even to [`PointwiseDelay`][test] is equivalent to global S2
for all four judgements. Suspend a region behind a unit handler and
call it from a second handler that ignores an address. `suspend`
uses just one outer stoup congruence, one lambda congruence and
reflexivity. The test supplies both weakened typings and allows
permissive exits or syntactic identity. The [converse proof][delay]
uses stoup β and unit β to remove the suspension, then applies the
[one-location weakening theorem][address].

This is a necessity result for the **pointwise relation**. It does
not imply that either final record rule forces S2. The direct proofs
can traverse stoup composition without that relation. They leave
open general meet with outer uniqueness, simulation or unrelated cuts across stoup or loop
laws, and hiding through witness-dependent cuts across such laws.
See also [the original domain reductions][basis] and [the independent
proof for returning ordinary programs][return].

## Reproduce

[Examples](Examples.lean) uses a recursive choice between exit and
re-entry on the heap domains of [`no_selector`][cells], a jump with
a witness-dependent payload, cuts inside a recursive body, and
composition of the two meet proofs.

```lean
import Silmaril.SSA.RecordDerivations.Thms

open SSA SSA.Std Ref BasePreservation.Escape RecordDerivations

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
    {L : LTyR (model N) Γ l} {M V : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)}
    {Y : sig.Ty} {B : LTyR (model N) (Y :: Γ) k}
    {m : RTm (model N) (Y :: Γ) l (.lab k)}

example (d : Outer Direct (.eqLab L t u M)) (e : Outer Direct (.eqLab L t u V)) :
    Proven (.eqLab L t u (M.meet V)) := RecordDerivations.meet d e

example (d : Outer RecordRule (.eqLab L.wk t.wk m B))
    (e : Outer RecordRule (.eqLab L.wk m u.wk B)) :
    Proven (.eqLab L t u B.ex) :=
  ex_record (Outer.step (.transLab d e) trivial)

#print axioms RecordDerivations.meet
#print axioms meet_record
#print axioms RecordDerivations.ex
#print axioms pointwise_delay_iff
```

```sh
m=Silmaril.SSA.RecordDerivations.Examples
lake build --wfail "+$m"
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
```

[rules]: ../Krishnaswami/Ref/Sound/Defs.lean
[specs]: ../Krishnaswami/Std/Specs/Defs.lean
[endpoints]: ../BasePreservation/Endpoints/Thms.lean
[api]: Thms.lean
[defs]: Defs.lean
[hide]: Hide/Thms.lean
[scope]: Hide/Defs.lean
[point]: Pointwise/Thms.lean
[test]: Pointwise/Defs.lean
[sat]: ../RecordSaturation/Thms.lean
[basis]: ../RecordBasis/README.md
[cells]: ../RecordBasis/Example/Thms.lean
[return]: ../ReturningRecords/README.md
[address]: ../BasePreservation/AddressTest/Thms.lean
[normal]: ../../Proofs/SSA/RecordDerivations/Normalize.lean
[merge]: ../../Proofs/SSA/RecordDerivations/Merge.lean
[logical]: ../../Proofs/SSA/RecordDerivations/Logical.lean
[call]: ../../Proofs/SSA/RecordDerivations/Call.lean
[reassemble]: ../../Proofs/SSA/RecordDerivations/Reassemble.lean
[rank]: ../../Proofs/SSA/RecordDerivations/Rank.lean
[descend]: ../../Proofs/SSA/RecordDerivations/Descend.lean
[simulation]: ../../Proofs/SSA/RecordDerivations/Simulation.lean
[images]: ../../Proofs/SSA/RecordDerivations/Images.lean
[delay]: ../../Proofs/SSA/RecordDerivations/Delay.lean
