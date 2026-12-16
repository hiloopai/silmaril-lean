# Neel Krishnaswami’s exchange of regions

**Neel Krishnaswami** proposed `commute-regions` in §4.8 of
*λ_lab with assertions: the calculus, powerset version*,
`notes/lab-assertions-powerset.md` in *ssa-v2*,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
The note’s SHA-256 is
`603629190d8b3ee940f5b1d15d467fbe4cd77757232f379365317e93ea108922`.
See the [attribution and provenance](../../NOTICES/KrishnaswamiSSA/README.md).
This is a new proof of his conjecture in Silmaril’s
[refined powerset calculus](AssertionPowerset.md). It uses his
intrinsically typed terms, substitutions and representation of control tags.

## Result

Two single-exit regions in the same immutable environment can execute
in either order before a common continuation. Every instruction kind
used on one side must commute with every kind on the other. There is
no independence condition within either region or on the continuation.

Writing `∗` for separating conjunction, the typings are

| Term | Input assertion | Output assertion |
| --- | --- | --- |
| First region | `U` | `J a` for result `a` |
| Second region | `V` | `D b` for result `b` |
| Continuation | `(J a ∗ D b) ∗ F` | `Q` |
| Either order | `(U ∗ V) ∗ F` | `Q` |

The spare frame `F` may depend on the immutable environment. Neither
region can read the other’s result. Both orders present the results
to the continuation in the same positions. The continuation may have
any exit type. Neither loop nesting nor the number of iterations is bounded.

## Public API

Declarations are in `Silmaril.SSA.RegionExchange`.

- [`Defs`](RegionExchange/Defs.lean) gives the exact terms `first` and
  `second`, with `SSA.Ren.swap` in the reversed order. `Primitive C G f g`
  asks only for the §4.7 equation on `calls f g` and `reversed f g`.
  These return the ordered result pair, on the separated preconditions
  and product postcondition of the two contracts. The premise ranges
  over arguments and contract ghosts.
- [`Thms`](RegionExchange/Thms.lean) provides `primitive_of_schema`,
  which derives both typings and the primitive equation when the paired
  instance belongs to the signature schemas `G`. `exchange_at` gives
  `C.EqDer G false true` at one environment. `exchange` gives
  `C.Proves G false` uniformly. The first Boolean disables §5.4
  extensionality. The second Boolean in `EqDer` permits structural
  framing, which [`Spec.eq_remove_frame`](AssertionPowerset/Structural/Thms.lean)
  can eliminate.
- [`Heap.Thms`](RegionExchange/Heap/Thms.lean) provides `heap_primitive`
  and `heap_exchange` for the existing read, write, allocate and free
  instructions. [`Kind.independent`](AssertionPowerset/HeapRules/Defs.lean)
  excludes allocation crossing deallocation in either direction.
  [`Heap.alloc_free_dependent`](AssertionPowerset/Instructions/Thms.lean)
  shows why separation alone does not justify that exchange.

## Why the loop case works

The [induction](../Proofs/SSA/RegionExchange/Induction.lean) moves a
primitive through the whole opposite derivation, then moves the first
derivation through the second. The induction invariant admits multiple
tagged exits on the side being traversed. Stoup substitution gives
[composition](../Proofs/SSA/RegionExchange/Composition.lean). A
[paired equation](../Proofs/SSA/RegionExchange/Primitive.lean) extends to
any expressible continuation by unpacking the pair and framing both calls.

For a loop with state tag `a` and invariant `I a`, let `b` be the result
of the other region. [The extended loop](../Proofs/SSA/RegionExchange/Carry.lean)
has state `(b, a)` and invariant `I a ∗ D b`. It preserves `b` on a
back edge and supplies it to the continuation on exit.
[Two simulations](../Proofs/SSA/RegionExchange/Loop.lean) reach this loop.

1. With the other region delayed until exit, the state map runs it and
   pairs its result with the tag. The induction hypothesis for one body
   proves the simulation square on both kinds of edge.
2. With the result already available, the state map simply pairs it with
   the tag. The square follows by dispatch and substitution.

Each simulation uses [fix-nat and fix-sim](../Proofs/SSA/RegionExchange/Simulation.lean).
The change of state in the first is effectful. No loop unrolling,
termination premise or region-exchange schema is needed.

## Scope

The proof uses the full predicate meta-logic, specialization at immutable
values and heap-indexed covers of the existing judgement. It establishes
derivability in that calculus. A finitary assertion language with restricted
ghosts or invariants would require a separate argument. The
[administrative equivalence](../Proofs/SSA/RegionExchange/Code.lean) used
to transport binders requires a derivation at every typing of either
endpoint. Lean uses ordinary function and proposition extensionality to
reason about predicates and families. The object-language behaviour
test is disabled.

Semantic equality follows by [`Spec.proves_sound`](AssertionPowerset/Equations/Thms.lean)
given valid instruction contracts and sound schemas. The existing
[`HeapTheory.models`](AssertionPowerset/HeapRules/Thms.lean) assumes
infinitely many locations. The heap derivation itself requires only
decidable equality of locations. The semantic observation is the
powerset model’s finite returns or fault under every frame. This result
makes no claim about execution traces or termination-sensitive equality.

## Check

```sh
root=Silmaril.SSA.RegionExchange.Heap.Thms
lake build --wfail "+$root"
make check CHECK_TARGETS="+$root"
lake env leanchecker --fresh "$root"
```
