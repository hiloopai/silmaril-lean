# Hiding an SSA witness while retaining the argument

[**Neel Krishnaswami**](../../../NOTICES/KrishnaswamiSSA/README.md) wrote
*ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
These are new Silmaril proofs about the original refined base calculus.
See `notes/lab-assertions.md` §§4.1, 4.11 and
`notes/lab-assertions-theory.md` and `notes/lab-assertions-proof.md` §1.9.

**Existential hiding holds for arbitrary label derivations when the
input passes the test below.** The two terms need not terminate or
be deterministic. A cut (label transitivity) can go through terms of
different shapes that use the witness. In particular, stoup β, fix
uniqueness, simulation, replacement and ghost operations are allowed.
Unrestricted §1.9 remains open here.

## Input test

Start with one arrow. Write `P(γ,y,x)` for its set of owned heaps at
environment `γ`, logical witness `y` and ordinary argument `x`. Let
`H(γ,x)` be its union over witnesses. The premise is a
[typed equation](../BaseRuleRepair/Records/Defs.lean) at `P` between
`t.wk` and `u.wk`, with exits `L.wk`. The conclusion at `H` has
terms `t,u`, exits `L` and the same entry grade. The two partial
typings erase entry grades as in the source. They also follow from the
[bare equation](../BasePreservation/Endpoints/Thms.lean).

Use the [123 rules](../Krishnaswami/Ref/Sound/Defs.lean),
[standard heap and five contracts](../Krishnaswami/Std/Specs/Defs.lean),
empty region axiom table and [sequential effects](../HeapTypicality/Blocks/Defs.lean).
Names form an infinite type with decidable equality. Assertions range
over equivariant predicates. There are no extra symbols, actions or
equations. Support, written `supp`, is the finite set of names in a value.

For each `γ,x`, put `d = |supp x ∖ supp γ|`. Count repeated names
only once. Look at the [minimal heaps](../RecordBasis/Defs.lean) of
`H(γ,x)`, removing heaps that strictly extend another admitted one.
[**InputCover**](Names/Defs.lean) requires at least one of these alternatives.

1. On **every** minimal heap, some admissible witness and `γ`
   together supply all the names of `x`.
2. On **every** minimal heap `w`, for **every** set of `d` addresses
   outside `supp(γ,x) ∪ dom w`, some witness admitting that very
   heap contains all those addresses in its support.

The alternative can vary with `γ,x`. Within it, the witness can
vary with the heap and requested set. Different minimal heaps at
the same `γ,x` cannot in general be distinguished by a program.

### Finitely many alias cases per heap

Let `B = supp(γ,x,w)` and `D = supp w ∖ (supp(γ,x) ∪ dom w)`.
A pointer in the heap may target an address in `D` even though no
cell there is owned. The second test at `w` is equivalent to the
following finite family of existential statements.

For every `T ⊆ D` of size at most `d`, there is an admissible
witness whose support contains `T` and at least `d − |T|` names
outside `B`. Indeed, a permutation fixing `B` can match those
outside names to any requested fresh set. It cannot move the names
in `T`. If `D` is empty, **one** witness with `d` or more names
outside `B` suffices. This is a count of distinct names, independent
of the shape of the argument. The predicates, witnesses and heaps
may still range over infinite sets.

## Why the whole equation can be reused

1. An [available, determinate packet](Defs.lean) relates the original
   argument `x`, a key `z` and temporary owned heap `p`. It can
   be placed beside any heap. At a given key, two splittings of one
   whole must agree on the payload and the remainder.
2. The [concrete packet](../../Proofs/SSA/WitnessPackets/Names.lean)
   uses the original argument sort as the key sort. On visible pairs
   it passes `x` unchanged with an empty packet. Otherwise it renames
   all `d` missing names to fresh cell addresses, writing the original
   name at each address. The key is the renamed value, including all
   tags, numbers and aliases. The direct case depends only on the
   orbit of `(γ,x)`, so the same test on `(γ,z)` identifies the
   route. The inverse permutation is determined on the support of
   the key. No permutation or witness is added to the syntax.
3. The [receiver](../../Proofs/SSA/WitnessPackets/Reader.lean)
   observes the payload, exhales the packet and jumps to its stoup
   with the original argument. Its entry assertion is
   `∃x. store(γ,z,x) ∗ P(γ,y,x)`. Stoup congruence wraps the
   **whole** given label equation with this one receiver. At the new
   entry [restricted substitution](../RecordSaturation/Names/Thms.lean)
   and region existential elimination suffice. Only the **key** needs
   to be visible. No unrestricted weakening of an equation is used.
4. The sender inhales the packet and passes the key. At the bare
   stoup, [β, observation, inhale–exhale cancellation and η](../../Proofs/SSA/WitnessPackets/Retraction.lean)
   prove that sending and receiving is the identity.
   [Cancel this encoding](../../Proofs/SSA/WitnessPackets/Hide.lean)
   at the original exits and reassemble record projections. Only
   auxiliary typings are rebuilt under binders. No execution of the
   clients or selection of the witness is required.

## API and limits

All names below are in `SSA.WitnessPackets`.

| Header | Theorems |
| --- | --- |
| [General packets](Thms.lean) | `ex_arrow` and `ex` hide at one entry and at a record. Each entry can use a different packet. |
| [Concrete construction](Names/Thms.lean) | `packet_of_basis` and `ex_of_basis` use `InputCover`. `packet_of_spare` and `ex_of_spare` use the spare-name alternative alone, allowing subheaps. |
| [Equivalent tests](Names/Thms.lean) | `spare_iff_basis`, `supplies_iff_orbits` and `supplies_iff_count` justify the minimal-heap, alias and count tests. |
| [Limits](Names/Thms.lean) | `packet_bound`, `packet_iff_of_one` and `base_obstruction`. |

**With at most one missing name per admitted argument, `InputCover`
is necessary and sufficient for a covering packet of any key sort.**
To see necessity, reserve the addresses in `supp(γ,x)` and use
availability. If the key introduces no further name, two disjoint
renamed copies of the packet could coexist at that key. Determinacy
then forces visibility of the argument from the key and environment.
Otherwise move a new key name to any requested free address while
leaving `γ,x` fixed and keeping the packet disjoint from the input.
[Coverage](../../Proofs/SSA/WitnessPackets/Bound.lean) supplies a
witness there. This argument proves the singleton bound even when
more than one name is missing.

This is a limit on the packet construction. Failure of the test
alone says nothing about nonderivability of an equation. For instance,
a name-free binary witness cannot supply a key for an argument with
a new address. The original binary meet and general existential questions
are not decided by this method. Applying
[`base_failure_iff`](../RecordSaturation/Single/Thms.lean), any actual
failure of hiding must have a one-entry, one-exit instance with a
**base witness** and an upward-closed entry. Both tests must fail at
one `γ,x`, possibly on different minimal heaps. The **argument** in
this reduction can still have any sort.

## Example without a branch selector

In the [example](Examples.lean), the argument is an address, and
the witness is a left or right address distinct from the argument.
The left tag requires one cell containing zero, the right tag one
cell containing one. The address of the owned cell is arbitrary.
No witness exposes the argument, and the heap does not determine
it. Every fresh key is allowed on either side.

The hidden entry is exactly the union for which
[`RecordBasis.Example.no_selector`](../RecordBasis/Example/Thms.lean)
rules out a typed branch dispatcher that becomes the identity when
its exits are folded. `Example.hide` needs only the single equation
at the stated tagged predicate. Two separate branch equations do
not supply that premise for free.

## Reproduce

Save the following public client as `Client.lean`.

```lean
import Silmaril.SSA.WitnessPackets.Examples
import Silmaril.SSA.BasePreservation.Endpoints.Thms

open SSA SSA.Std Ref HeapTypicality BaseRuleRepair RecordSaturation WitnessPackets
open RecordBasis.Example (Loc)
open WitnessPackets.Example (Witness tagged)

variable {l : sig.LTy} {L : LTyR (model ℕ) [] l} {φ : Fx}
  {t u : RTm (model ℕ) [] l (.lab (.arr Loc))}
  {m : RTm (model ℕ) [Witness] l (.lab (.arr Loc))}

-- The middle label can depend on the witness and change shape.
example (a : Der (specs ℕ) (effects ℕ) (.eqLab L.wk t.wk m (.arr Loc tagged φ)))
    (b : Der (specs ℕ) (effects ℕ) (.eqLab L.wk m u.wk (.arr Loc tagged φ))) :
    TypedEquation (specs ℕ) (effects ℕ) L t u (.arr Loc (hidden tagged) φ) := by
  have d := a.transLab b
  obtain ⟨dt, du⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) d
  exact ex_of_spare WitnessPackets.Example.spare ⟨dt, du, d⟩

example : visible tagged = .bot := WitnessPackets.Example.invisible

#print axioms WitnessPackets.ex
#print axioms WitnessPackets.ex_of_basis
#print axioms WitnessPackets.supplies_iff_orbits
#print axioms WitnessPackets.packet_iff_of_one
#print axioms WitnessPackets.base_obstruction
```

```sh
m=Silmaril.SSA.WitnessPackets.Examples
lake build --wfail "+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
```
