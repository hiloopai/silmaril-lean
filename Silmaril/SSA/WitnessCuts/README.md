# Hiding a witness used by an intermediate SSA label

[**Neel Krishnaswami**](../../../NOTICES/KrishnaswamiSSA/README.md)
designed *ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
These are new Silmaril proofs about `notes/lab-assertions.md` §§4.1,
4.11, and `notes/lab-assertions-theory.md` and
`notes/lab-assertions-proof.md` §1.9.

**Existential hiding holds across arbitrarily many witness-dependent
cuts through stoup and loop congruences** under the endpoint and
derivation checks below. A cut is a use of label transitivity.
Intermediate labels can use the witness in code or ghost predicates.
Successive congruences can use different stoup refinements and
recursive invariants. There is no termination, determinism, visibility
or witness selection premise. Unrestricted §1.9 remains open here.

## Statement and scope

Use the original [123 rules][rules], [five standard contracts][specs],
empty equation table and `HeapTypicality.effects`. Names have decidable
equality and form an infinite type. Assertions are arbitrary equivariant
predicates. Assume an equation `L.wk ⊢ t.wk = u.wk : B` in context
`Y :: Γ`. The two endpoints and stoup omit the witness. The
conclusion is `L ⊢ t = u : B.ex` in `Γ`, with the original grades and
terms. At each arrow, hiding takes the union of admitted inputs over
values of `Y`. Empty witness sorts are allowed. The two partial endpoint
typings with entry grades erased follow by [presupposition][endpoints].

Start with [`SSA.WitnessCuts.ex`][api].

* **Derivation.** Use `Outer Congruence`. Follow outer label inferences
  through symmetry, transitivity, reflexivity, subtyping, narrowing,
  framing, grade changes and *all* congruences. Stop at every typing
  and region proof. These can use any rule. For instance, under lambda
  congruence there is no restriction on transitivity or replacement.
* **Endpoints only.** Walk the two labels through products, projections,
  stoup lets and fixes, stopping at lambdas. At each let or fix reached
  this way, its **second operand** must be ordinary λ_lab without
  allocation (`Nonallocating`). It may read, write, free, invoke the
  scheduler and recurse. There is no such test on the whole first
  operand, on a lambda outside the checked operands or on the terms
  introduced by transitivity. `ex_nonallocating` is a convenient
  corollary when both complete labels are nonallocating.

### Combining congruences with other laws

For more freedom, choose a [`Spine`][defs] marking the congruences to
align. `Path` records the original inferences and `Path.derive` erases
the index. `align` computes a common spine for `Outer Congruence`
without any extra premises. With a hand-chosen spine, stop early in
either of two ways.

| Leaf | Permitted proofs |
| --- | --- |
| `.leaf` | `Outer RecordRule`, including projections, product and arrow η, and cuts through completely different terms. `record_of_leqv` converts **any** ordinary λ_lab equation, including stoup β, fix β, naturality, diagonal and pure uniformity, from a single partial typing. Allocation is allowed in this conversion. |
| `.independent` | [`Scoped`][scoped] with witness-free ends. Allows all loop laws, including refined uniqueness and simulation. These subterms can be witness-free even when the whole cut term uses the witness. |

Structural rules and transitivity are available at every node. The
endpoint test applies only to exposed lets and fixes. If a whole
second operand must be nonallocating, this still covers *all* code
inside that operand, even beyond a leaf.

* `Path.localize` builds a `Scoped` proof at the **unchanged** stoup
  and entry in the witness context. Use it as a premise under further
  loop laws or stoup β.
* `Path.ex` gives the original hiding conclusion. `Path.hide` also
  hides a witness-dependent stoup.
* [`typing_iff`][clients] independently characterizes exact partial
  typability for nonallocating labels at arbitrary exits. It checks
  fault freedom and return obligations on the owned heap alone.

## Why the internal interfaces can change

Consider two comparisons of `fix s t`, with intermediate loop
`fix m n`. The two derivations may use private stoups `K₁`, `K₂`
and loop invariants `I₁`, `I₂`. Neither `m` nor `n` has to descend
to the smaller context.

1. [Close][normal] each set of inputs under all disjoint frames.
   Restrict the comparisons of the first operands to the
   **intersection** of the closed stoup domains. Compare the bodies
   at the intersection of the closed invariants. This still covers
   every requested input. Intersect *before* hiding so both sides
   refer to the same witness. Record meet would take a union here.
2. Each body arrow has a semantic [obligation][demands] for each
   return or back edge. Transfer both obligations along the original
   agreement of outcomes through `n`. The two end bodies now meet
   both obligations. Only their safety and outcomes representable
   with no bound names are needed. A middle term can generate private
   names even on a run with such an outcome.
3. [Recover the two typings][back] at the intersected interfaces.
   Each separated postcondition of a [nonallocating action][actions]
   is realized by a machine step with no fresh names. Pull safety
   and the return test back through a continuation. At a loop the
   states passing this test form a postfixed point of the existing
   [backwards calculation][wp]. This requires no returning path.
   The argument uses semantics only to recover typings. It never
   infers an equation between arbitrary programs from their outcomes.
4. [Push transitivity inward][core] on each operand. Rebuild the
   congruence using the recovered typings. A [total identity
   simulation][restore] changes exits without moving a comparison
   under a new binder. Its auxiliary cuts use only the two endpoints.
   [Reassembly][realize] leaves witness-dependent cuts inside record
   comparisons, where the [existing proof][previous] eliminates them
   by region equations. The same intersection argument for a stoup
   let has no back edge.

## Remaining gap

A chain can change its outer form, for example by interleaving
stoup β or refined simulation with a cut through a witness-dependent
loop. There need not be a common exposed congruence or an available
leaf proof. Also, for allocating or ghost receivers the new typing
argument does not recover the intersected interface. An outcome with
a private name can have different representatives at two contracts.
Agreement on outcomes with no bound names does not constrain those
returns. These are limits of the transformation. No counterexample to
the final existential rule is claimed.

Passing a witness in every entry payload instead gives an obligation
at `(y,x)`. Dropping `y` is total in the forward direction. Recovering
an equation at `x` after dropping `y` would need a separate cancellation
proof. An executable section cannot be assumed even for two tags
([overlapping heaps][basis]). The proof above does not introduce that
interface or assume global weakening.

## Reproduce

[Examples.lean](Examples.lean) gives a scheduler loop taking two
addresses. A round can jump back or pass the first address to its
handler. `Example.uses_witness` rules out writing the middle loop as
a weakening. `Example.cut` varies both the stoup and the invariant
and expands a stoup β inside the right loop. `Example.domain`
computes the hidden input and leaves the second address unrestricted.

Save the following client as `Client.lean`.

```lean
import Silmaril.SSA.WitnessCuts.Examples

open SSA SSA.Std Ref BasePreservation.Escape RecordDerivations WitnessCuts

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {L : LTyR (model N) Γ l} {t u : RTm (model N) Γ l (.lab k)}
  {Y : sig.Ty} {B : LTyR (model N) (Y :: Γ) k}
  {m : RTm (model N) (Y :: Γ) l (.lab k)}

example (a : Outer Congruence (.eqLab L.wk t.wk m B))
    (b : Outer Congruence (.eqLab L.wk m u.wk B))
    (ht : Nonallocating t) (hu : Nonallocating u) :
    Proven (.eqLab L t u B.ex) :=
  ex_nonallocating (Outer.step (.transLab a b) trivial) ht hu

example : ¬ Omits WitnessCuts.Example.middle := WitnessCuts.Example.uses_witness

#print axioms WitnessCuts.typing_iff
#print axioms WitnessCuts.Path.localize
#print axioms WitnessCuts.ex_nonallocating
#print axioms WitnessCuts.Example.hidden
```

```sh
m=Silmaril.SSA.WitnessCuts.Examples
lake build --wfail "+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
```

[rules]: ../Krishnaswami/Ref/Sound/Defs.lean
[specs]: ../Krishnaswami/Std/Specs/Defs.lean
[endpoints]: ../BasePreservation/Endpoints/Thms.lean
[api]: Thms.lean
[defs]: Defs.lean
[clients]: Clients/Thms.lean
[scoped]: ../RecordDerivations/Hide/Defs.lean
[normal]: ../../Proofs/SSA/WitnessCuts/Normalize.lean
[demands]: ../../Proofs/SSA/WitnessCuts/Domains.lean
[back]: ../../Proofs/SSA/WitnessCuts/Backward.lean
[actions]: ../../Proofs/SSA/WitnessCuts/Actions.lean
[wp]: ../RestrictiveExits/Sequential/Defs.lean
[core]: ../../Proofs/SSA/WitnessCuts/Core.lean
[restore]: ../../Proofs/SSA/WitnessCuts/Exits.lean
[realize]: ../../Proofs/SSA/WitnessCuts/Realize.lean
[previous]: ../RecordDerivations/README.md
[basis]: ../RecordBasis/README.md
