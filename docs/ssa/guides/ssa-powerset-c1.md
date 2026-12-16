# Historical powerset C1 and finite proofs

**[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)** wrote
*λ_lab with assertions, the calculus, powerset version*
(`notes/lab-assertions-powerset.md`) and the earlier
`notes/lab-assertions-ideas.md` in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. The finite presentation,
counterexample and proofs below are Silmaril additions. They use the
original λ_lab syntax, substitution and translation. See also the
[assertion transformer comparison](../ssa-v2/comparisons/transformers.md).

**A finite guarded proof need not give a finite §4 proof, even at two
independently derivable §3 typings.** The equation below holds in every
§6 implementation and every guarded indexed Elgot Freyd model with the
framed postcondition law of *ideas* §6.4. It fails to have even a pointwise
proof in the larger control calculus. [`counterexample`][main] and
[`in_every_model`][guard] give the two sides of the comparison.

## One call with two ghosts

Take the four required heap instructions, their six equations and §1.1
independence. Add a single instruction `f : Loc × Val → 1 + 1`, with
no new independence pairs or equations. Its ghost also has type
`1 + 1`. Both ghosts have precondition `emp`. The postcondition at
argument `(l, w)` is given by the table.

| Ghost | Left result | Right result |
|---|---|---|
| Left | `emp` | `emp` |
| Right | `emp` | `l ↦ w` |

Compare these [regions][defs] at `emp` with one exit accepting
`emp` for either bit.

```text
forward     let b = f(u); k(b)
constant    let b = f(u); k(ιl ())
```

Each has a single finite typing by stoup, jump, op with the left
ghost and empty frame, and consequence. Under I2 the *same*
implementation must satisfy both ghosts. On a right return the same
output heap would have to be the input frame, and also that frame
extended by a singleton. Cancellation rules this out. A call may still
have no returns. Always returning left without changing the heap gives
a total implementation. See [`finite_typed`, `valid_left`,
`triple_inter`, `only_left` and `equivalent`][sep].

## Why the guarded proof works

Fix the pure interpretation and all predicates as in §1.3. Every [framed
contract instance][cts] chooses the argument, ghost and frame before
the result. [`concrete_models`][guard] validates their postcondition
insertion laws by I2. Each §6 implementation has its corresponding
tagged embedding. In an abstract model the interpretation of a tagged
call need only satisfy those laws.

1. Split the input into two frames according to whether `l` is vacant.
   Occupancy is expressible as `(l ↦ −) ∗ ⊤`. Use its negation for vacancy.
2. In either frame insert both postcondition guards into the same
   continuation. The guard meet law intersects them (`bind_inter`).
   On a right return the left ghost preserves the vacancy test. The
   right ghost requires a vacant frame but an occupied output. These
   requirements cannot both hold.
3. On the intersection the two jump arguments agree. Use pure
   substitution under the guard, then union. The result holds on the
   entire input space, as required for `emp ∗ ⊤`.

The split matters. Saturating the two posts by arbitrary extensions
*before* intersecting them would allow a right result. [`guarded_der`][guard]
works on `Symbols.label` of the two original terms, and `guardProof`
adds the framed input guard of [`Guarded.abstract_complete`][prior].
The model theorem works in any hom universe. Imposing additional sound
heap laws on the class retains the equation. This proof uses neither
iteration nor an oracle for equality of computations.

## Why §4 cannot prove it

The source limits proof trees even when the predicates or their domains
are infinite. These are the correspondences in the [finite rules][rules].

| Source | Representation |
|---|---|
| §§1.3, 3 | `Pred` uses a family of heap sets over ghost parameters, ordinary environments and label inputs. Entailment is inclusion. `Typing` retains a single body proof for op, fix and existential elimination. `Witness` can depend on the environment. |
| §§4.1–4.5 | `Proof` includes congruences, structural rules, the port's `Spec.Plain` equations, zero elimination and rewrite. `endpoints` recovers two finite typings. Unconditional value equality is granted whenever the pure maps agree, an upper bound on §4.2. |
| §4.6 | `Proof.unif` checks the square at the invariant and requires `h.Pure`. The three unconditional fix equations use `Spec.Plain`. |
| §4.7 | `Leaves` can specify a particular stoup and substitution instance. `fromSchemas` allows all typed instances on extensions of a footprint. [`head_op`, `head_change`, the six `uniform_*` heap lemmas and `uniform_commute`][heap] include the mandatory rules with arbitrary continuations. Allocation followed by free uses infinitely many locations. |

[`specialize_proof`][finite] sends a **single** finite proof to a
`Spec.Proves` proof at each parameter. No converse is assumed.
The latter allows singleton covers, a separate proof at each result
and effectful simulation. [`not_at`][sep] rules out even that proof at
**one** fixed argument for every exit type, whenever the entry contains
the empty heap. [`not_finite`][main] therefore applies to every subset
of the enlarged signature leaves, including just the mandatory ones.

The separating interpretation keeps all heap operations fixed. It adds
the supplied cell on vacancy and returns right, with no returns on
collision. It violates I2 for the left ghost. Its purpose is to test
**proofs**. [`change_model`][transport] preserves derivations, and
[`equal_up`][closure] shows they remain sound when both sides of
each contract allow arbitrary spare resources. In this weakened test
the extra cell can count as spare for the left ghost. All allowed
equation leaves still hold because they are uniform over replacements
of the call. At the empty heap the two jumps send different tags.

## Scope of C1

The powerset note §7.4 asks for a class containing §6 and leaves its
definition open. Its §5.3 suggests guards but excludes `assume` and
`choose` from the core grammar. The result refutes the proposed
reflection of exact guarded laws to **unextended** §4. It also refutes
completeness for §6 alone. It preserves completeness of the separate
guarded language for its own models.

There is a further necessary condition on **any** proposed class if
completeness ranges over all semantically valid equations. The
forwarding term has a finite typing at each advertised exit predicate
(`typed_post`). At their intersection it has no typing even pointwise
(`not_typed_inter`). Thus a class validating both instances and
closing semantic exit guarantees under binary intersection cannot
reflect even reflexivity there ([`no_meet_completeness`][main]).
This second argument uses no guard law. It concerns typing. The first
argument applies even when §3 typings are required in advance.

An alternative abstract class without these closure properties is
unspecified. The counterexample does not rule out every possible class
containing §6 or decide completeness for other signatures. The optional
§5.4 extensionality rule proves this pair at the common exit type.
The [premise-free repeated-scan separation](https://github.com/hiloopai/silmaril-lean/pull/12633)
concerns a different comparison. There singleton agreements recover
the optimization on finite input types. Here the failure is already
pointwise.

## Reproduce

The [public client][checks] instantiates countably infinite locations,
unit cell values and no pure instructions. Names are relative to
`Silmaril.SSA.PowersetC1`.

```lean
import Silmaril.SSA.PowersetC1.Checks

open Silmaril.SSA.PowersetC1 SSA.SepAlg

example (c : Call Example.data) :
    GuardProof (spec Example.data c) (forward Example.data) (constant Example.data)
      (fun _ _ => {emp}) :=
  (counterexample Example.data c (0, ())).2.2.1

#print axioms counterexample
#print axioms in_every_model
#print axioms no_meet_completeness
```

```sh
lake build --wfail +Silmaril.SSA.PowersetC1.Checks
make check CHECK_TARGETS="+Silmaril.SSA.PowersetC1.Checks +Silmaril.SSA.PowersetC1.Thms"
lake env leanchecker --fresh Silmaril.SSA.PowersetC1.Checks
```

[main]: ../../../Silmaril/SSA/PowersetC1/Thms.lean
[defs]: ../../../Silmaril/SSA/PowersetC1/Defs.lean
[sep]: ../../../Silmaril/SSA/PowersetC1/Separation.lean
[guard]: ../../../Silmaril/SSA/PowersetC1/Guarded.lean
[cts]: ../../../Silmaril/SSA/PowersetC1/Contracts.lean
[rules]: ../../../Silmaril/SSA/PowersetC1/Rules.lean
[finite]: ../../../Silmaril/SSA/PowersetC1/Finite.lean
[heap]: ../../../Silmaril/SSA/PowersetC1/HeapLaws.lean
[prior]: ../../../Silmaril/SSA/PowersetComparison/Guarded/Thms.lean
[transport]: ../../../Silmaril/SSA/PowersetComparison/Transport/Thms.lean
[closure]: ../../../Silmaril/SSA/PowersetComparison/Closure/Thms.lean
[checks]: ../../../Silmaril/SSA/PowersetC1/Checks.lean
