# Combining two refined SSA label equations

[**Neel Krishnaswami**](../../../../NOTICES/KrishnaswamiSSA/README.md)
states the binary record rule in *ssa-v2* at
`80df7eaef18731316a51ccf036a32b6eb662b033`, `notes/lab-assertions.md`
§§4.1, 4.11 and `notes/lab-assertions-theory.md` §1.9.
These new Silmaril proofs derive cases of the **literal conclusion**
of `notes/lab-assertions-proof.md` §1.9, including one proof using
loop congruence where the other uses simulation.

Given two proofs of `L ⊢ t = u`, one at entry record `M`, one at
`V`, the result is `L ⊢ t = u : M.meet V`. At each arrow this
admits the **union** of the two input domains. The stoup (available
exits), programs and specified record grades are unchanged. The proofs
use the original [123 rules][der], [five contracts][specs], empty
region axiom table and `HeapTypicality.effects`. Names form an
infinite type with decidable equality.

**Unrestricted binary meet remains open.** The results below inspect
the two derivations. There is no termination test on the handlers,
choice of a branch based on the heap, or extra weakening premise.

## Choosing a theorem

Use the [public header][api] in `SSA.WitnessCuts.Binary`.

* Start with `meet` for two [outer congruence proofs][path].
  Follow structural rules, symmetry, transitivity and every label
  congruence, stopping at typings and region equations. These can
  use all rules. The two proofs can have completely different cuts
  (uses of transitivity). On **either one** of the final endpoints,
  require ordinary code without allocation at the second operand
  of each exposed stoup let and fix. Reading, writing, freeing,
  scheduler choice and recursion are allowed. `meet_nonallocating`
  checks one whole endpoint instead.
* For mixed rules, use [`Chain.meet`][api]. Embed a [`Path`][path]
  with `.path`. Interleave identity simulations, congruences,
  structural rules and arbitrary cuts. `Chain.sim` checks the
  original premises with a stoup mediator, ordinary left round
  (allocation allowed), and an [outer record proof][records] of
  the square. The two recursive invariants need not agree. The
  seed need not type at the square's stoup. `Chain.derive` recovers
  the original equation. `Chain.join` also meets different stoups.
* [`Match`][defs] only inspects the final pair of terms and the
  two choices of which congruences to decompose. At each changed
  loop or stoup let **either** receiver can supply the nonallocation
  test. The side can vary. An unchanged first operand of a stoup let
  needs neither test. Both record leaves can contain unrelated
  proofs. Identical terms, root β in either direction and ordinary
  λ_lab conversions need no further alignment. The two spines may
  differ there. `meet_paths` accepts existing paths directly.
* `meet_unique` combines two uses of uniqueness with the **same
  candidate, seed and body**, possibly different variant sorts,
  well-founded orders, stoups and decrease proofs. Match the two
  candidate equations. `unique_union` accepts an already derived
  candidate equation on the union from any source.
* `meet_simulation` combines two simulations with the **same
  programs and total mediator**. Match the two squares. Both uses
  must have a deterministic mediator, or both must have a
  deterministic first round and nonblocking second round. The
  auxiliary invariants, stoups, modes and grades may differ.

## Why the cuts need not coincide

[Normalize each chain][trace] separately. As in [witness hiding][hide],
a cut intersects the two internal domains after closing inputs under
disjoint frames. A simulation needs an extra step. The whole loop
typing tells us which exits the seed actually accepts. The independent
round typing bounds each back edge by the invariant. Keep both facts,
even if the simulation was checked at a more permissive stoup.

[One induction][merge] unites the resulting domains across proofs.
[Invert the endpoint typings][inspect] to recover two actual stoups
and two actual invariants, including through existential hiding, meet,
framing, effect transfer and total recursion. Suppose the normalized
round comparison admits `C` and the two endpoints use `F` and `G`.
The requested inputs lie in `J = C ∩ F ∩ G`.

1. [Transfer the exit obligations][rebuild] along the round agreement.
   Recover a partial typing at the intersection for **one** body
   using [`Fits.typing`][fits]. Congruence changes the seed there.
2. [Change the body][square] by identity simulation from `J` into
   `G`. The opposite body keeps its own invariant. Ordinary product
   η supplies exactly the substituted left term of the square.
   Neither loop has to type after unfolding.
3. [Restore the stoup][restore] from the two original endpoint
   typings. Every comparison in this construction is a derivation.
   Agreement of outcomes supplies typing obligations only.

For [uniqueness][rank], embed the ranks in a disjoint sum with a
well-founded lexicographic order. An empty frame ties each sum value
to its original rank. On this frame the added value contributes no
new names, so [restricted substitution][transport] transports even
an unrestricted decrease proof. Hide the old rank by the **typing**
rule. Hiding the sum rank admits exactly the union of the old
existential domains. Apply one original `fixUnique`. For
[simulation][sim], the meet preserves the common effect guarantees
and totality of the mediator.

## Where alignment stops

Arbitrary changes of outer form at cuts need not admit either chain.
In particular, the two last theorems do not align a uniqueness proof
with a different simulation, two different mediators, or simulations
that rely on different effect disjuncts. An independent leaf of a
hiding path alone supplies no binary comparison. The intersection
argument also lacks a general typing theorem for two changed
allocating or ghost receivers. These limits give no counterexample to
§1.9. See also the earlier [direct and record-only results][records].

## Reproduce

The [example][example] uses the two cell domains of
[`no_selector`][cells]. A scheduler round returns an address or
jumps back. One derivation changes the seed first by congruence.
The other inserts a ghost fresh-name binder first by simulation,
with the right invariant enlarged to all heaps.

Save this public client as `Client.lean`.

```lean
import Silmaril.SSA.WitnessCuts.Binary.Examples

open SSA SSA.Std Ref BasePreservation.Escape RecordDerivations WitnessCuts

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
    {L : LTyR (model N) Γ l} {M V : LTyR (model N) Γ k}
    {s t u v : RTm (model N) Γ l (.lab k)}

example (a : Outer Congruence (.eqLab L t s M)) (b : Outer Congruence (.eqLab L s u M))
    (c : Outer Congruence (.eqLab L t v V)) (d : Outer Congruence (.eqLab L v u V))
    (h : Nonallocating u) : Proven (.eqLab L t u (M.meet V)) :=
  Binary.meet_nonallocating (Outer.step (.transLab a b) trivial)
    (Outer.step (.transLab c d) trivial) (.inr h)

example : ¬ Nonallocating Binary.Example.ghost := Binary.Example.ghost_outside

#print axioms Binary.Chain.meet
#print axioms Binary.meet_nonallocating
#print axioms Binary.meet_unique
#print axioms Binary.meet_simulation
#print axioms Binary.Example.merged
```

```sh
m=Silmaril.SSA.WitnessCuts.Binary.Examples
lake build --wfail "+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
```

[der]: ../../Krishnaswami/Ref/Sound/Defs.lean
[specs]: ../../Krishnaswami/Std/Specs/Defs.lean
[api]: Thms.lean
[defs]: Defs.lean
[path]: ../Defs.lean
[records]: ../../RecordDerivations/README.md
[hide]: ../README.md
[fits]: ../Clients/Thms.lean
[restore]: ../../RecordSaturation/Thms.lean
[transport]: ../../BasePreservation/AddressTest/Thms.lean
[example]: Examples.lean
[cells]: ../../RecordBasis/Example/Thms.lean
[trace]: ../../../Proofs/SSA/WitnessCuts/Binary/Traces.lean
[merge]: ../../../Proofs/SSA/WitnessCuts/Binary/Merge.lean
[inspect]: ../../../Proofs/SSA/WitnessCuts/Binary/Inspect.lean
[rebuild]: ../../../Proofs/SSA/WitnessCuts/Binary/Rebuild.lean
[square]: ../../../Proofs/SSA/WitnessCuts/Binary/Square.lean
[rank]: ../../../Proofs/SSA/WitnessCuts/Binary/Rank.lean
[sim]: ../../../Proofs/SSA/WitnessCuts/Binary/Simulation.lean
