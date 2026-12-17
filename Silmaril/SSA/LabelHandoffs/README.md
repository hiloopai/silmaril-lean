# Label meet and hiding when calls pass on argument names

[**Neel Krishnaswami**][notice] designed *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
In `notes/lab-assertions.md` §4.11 and `notes/lab-assertions-theory.md`
§1.9 he states two derived rules. The argument in
`notes/lab-assertions-proof.md` §1.9 calls a label at a new parameter.
These are new Silmaril proofs of that step and both rules for a class
of derivations that can include stoup lets, loops and transitivity.

**Check the arguments passed between handlers.** No cell has to be
named by the surrounding context. There is no test on the footprint
of a ghost observation or on individual replacements in a region.
The conclusion is a finite derivation with the original terms and
grades. Unrestricted meet, hiding and weakening remain [open][ledger].

## Using the proof

In [`SSA.LabelHandoffs`][api], `Proven` uses the historical
[123 rules][rules], [five standard contracts][specs], the empty
region axiom table and `HeapTypicality.effects`. Names form an infinite type
with decidable equality. Assertions are equivariant.

| Source claim | Additional premise | Proof |
| --- | --- | --- |
| Meet the two entry records, taking the union of inputs at each arrow | Two [`Flow`][defs] proofs with the same endpoints. The intermediate labels, cuts and interfaces may differ. | `meet`, or `join` to meet distinct stoups too |
| Hide a witness in the entry record | One `Flow` proof in the extended context. Endpoints and stoup omit the witness. Intermediate terms may use it. | `ex`, or `hide` to quantify a dependent stoup too |
| Open an equation at a new parameter and jump to each endpoint | Either annotation of `Flow` | `Flow.opened`, `Flow.call`, `Flow.normalize` |

`Flow false` may forget argument names at the final exit.
`Flow true` passes them on. At a lambda, the latter strengthens the
exit predicate to require that the next argument contain **all** names
of the current argument. The two values can have different sorts.
A name stored only in the heap does not pass this check.

* Use `.congLam` with an original region equation at the specified
  exits. For `Flow.forward`, give the two partial typings at the
  stronger exits and the equation at **any** exits.
* In `.bind` (stoup congruence) and `.loop` (recursive congruence),
  the second operand must forward. The first can finish.
  `Flow.inlineVia` [combines][inline] three region equations and two
  forwarding typings across congruence, stoup β and transitivity.
* `Flow.step` and `Flow.typeStep` take original inferences with
  annotated premises. The [internal rules][defs], including measured
  uniqueness and simulation, use `true` in this uniform form.
  `.done` forgets forwarding. `.recheck` recovers it for an equation
  from two forwarding typings at the new exits.

## Why opening works

1. `Flow.substitute` and `Flow.substitute_type` restrict entries to
   arguments containing a finite set of names chosen equivariantly
   from the new environment. The set must cover all names missing
   after substitution. A forwarding proof imposes the same test on exits.
2. [Inside a lambda][body] the argument is already part of the old
   environment. On the tested inputs, substitution under this binder
   therefore loses no names. [Restricted transport][transport] applies
   to the **whole** region proof. The test owns the empty heap.
   Forwarding [preserves the test][travel] across calls and recursive
   re-entry. It [commutes][filter] with framing, rank decrease and hiding.
3. At the jump with the new variable itself, the inclusion test is
   reflexive. [Rebuild][records] each arrow by η and each product by
   projection. This gives `Outer RecordRule` at the original judgment,
   so [record meet and hiding][record] apply. Typings and region proofs
   underneath can still use all 123 rules.

**Limit of this strategy.** `normalization_iff` proves that converting
*every* original label equation to `Outer RecordRule` is equivalent to
weakening all four judgments (S2). In one direction, weaken and rebuild
by η. In the other, [reflect the record equation][reflect] of two
lambdas ignoring an address, then apply [`weakening_iff`][s2].
A sender that passes unit can lose the only copy of a newly exposed
address. The annotation does not justify opening the next arbitrary
handler in that case. The equivalence proves no converse from either
final rule to S2 and supplies no countermodel.

## Empty context, one owned cell

The [programs][client-defs] take an arbitrary address. One allocates
a cell containing 2, forwards the original address and checks a ghost
predicate before returning unit. The other just allocates and returns
unit. Both retain the allocation. The input owns one cell containing
0 or 1 at **any** key, which need not equal the argument.

The [client][client] derives the equation in two ways. `meet_test`
uses separate chains for the two numbers. `ex_test` hides the **key**
in a single chain. A middle handler observes the predicate at that
key. `uses_witness` proves that this intermediate label cannot be
written as a weakening. `domain_eq` identifies the two conclusion
domains. The example tests the given proof paths even though, for
these specific programs, `compare` can also run directly on the union.

[Reversible exchanges and branch selection][limits] cannot resolve
this meet domain. For hiding, [`no_packet`][depends] excludes
every [covering witness packet][packet]. At argument 0 on the minimal
heap with key 1, only witness 1 is admitted. It supplies neither the
argument 0 nor a fresh packet key 2.

Save this as `Client.lean`. The second example allows an arbitrary
witness-dependent middle label and different proofs on either side.

```lean
import Silmaril.SSA.LabelHandoffs.Example.Thms

open SSA SSA.Std Ref BasePreservation.Escape LabelHandoffs
open LabelHandoffs.Example
open RecordBasis.Example (Loc)

example : Proven (.eqLab exits (checked either) (bare []) (domain either)) :=
  domain_eq ▸ LabelHandoffs.ex cut

example {l : sig.LTy} {L : LTyR I [] l} {t u : RTm I [] l (.lab Next)}
    {v : RTm I [Loc] l (.lab Next)}
    (a : Flow false (.eqLab L.wk t.wk v (domain selected)))
    (b : Flow false (.eqLab L.wk v u.wk (domain selected))) :
    Proven (.eqLab L t u (domain either)) :=
  domain_eq ▸ LabelHandoffs.ex (Flow.step (.transLab a b))

#print axioms LabelHandoffs.meet
#print axioms LabelHandoffs.ex
#print axioms normalization_iff
#print axioms LabelHandoffs.Example.no_packet
```

```sh
m=Silmaril.SSA.LabelHandoffs
lake build --wfail "+$m.Example.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
make check CHECK_TARGETS="+$m.Thms +$m.Example.Thms"
lake env leanchecker --fresh "$m.Example.Thms"
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md#original-import
[ledger]: ../../../docs/ssa/ssa-v2/current.md#remaining-proof-questions
[rules]: ../Krishnaswami/Ref/Sound/Defs.lean
[specs]: ../Krishnaswami/Std/Specs/Defs.lean
[api]: Thms.lean
[defs]: Defs.lean
[body]: ../../Proofs/SSA/LabelHandoffs/Body.lean
[transport]: ../BasePreservation/AddressTest/Thms.lean
[travel]: ../../Proofs/SSA/LabelHandoffs/Travel.lean
[filter]: ../../Proofs/SSA/LabelHandoffs/Filter.lean
[inline]: ../../Proofs/SSA/LabelHandoffs/Inline.lean
[records]: ../../Proofs/SSA/LabelHandoffs/Records.lean
[record]: ../RecordDerivations/README.md
[reflect]: ../RecordDerivations/Pointwise/Thms.lean
[s2]: ../BasePreservation/Abstraction/Thms.lean
[client-defs]: Example/Defs.lean
[client]: Example/Thms.lean
[depends]: ../../Proofs/SSA/LabelHandoffs/Depends.lean
[limits]: ../EntryRetractions/Examples.lean
[packet]: ../WitnessPackets/Names/Thms.lean
