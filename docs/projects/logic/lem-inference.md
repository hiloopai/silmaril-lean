# First-order type inference for Lem

## Solving equality constraints

[Types and solver](../../../Silmaril/Logic/Lem/Inference/Unify/Defs.lean) ·
[Laws](../../../Silmaril/Logic/Lem/Inference/Unify/Thms.lean) ·
[Tests](../../../Silmaril/Logic/Lem/Inference/Unify/Tests.lean)

Import `Silmaril.Logic.Lem.Inference.Unify.Thms` and open
`Silmaril.Logic.Lem.Inference`. A signature supplies a type of resolved
constructor identities `H` with decidable equality and a function
`ar : H → Nat`. In `Mono ar`, `.var x` is flexible. A `.con h args` is
rigid and has exactly `ar h` arguments in order. Use distinct nullary heads
for the type parameters of a declaration being checked. Resolve aliases and
check source arities before constructing these types.

`solve cs` accepts a list of pairs. A solution makes the two types of every
pair equal by simultaneous substitution. The solver decomposes equal heads,
drops reflexive equations, rejects clashes and proper occurrences, and
substitutes one binding throughout the remaining equations at each step.
Rewriting can expose further clashes and cycles. The recursion bound counts
distinct input variables. Elimination removes one from the support, even if
rewriting grows the types. The implementation favors simple finite trees.
It can duplicate large types and does not retain source locations.

- `solve_isSome_iff` characterizes success by the existence of any solution.
- `solve_principal` proves that a returned `μ` solves the equations and
  `μ.seq σ = σ` for every solution `σ`. Composition applies `μ` first.
- `Principal.factors_iff` characterizes all solutions as further instances
  of `μ`. `Principal.idempotent` gives `μ.seq μ = μ`.

The laws quantify over arbitrary finite equations and substitutions on all
natural-number indices. There is no supplied fuel, freshness or satisfiability
premise on the success equivalence.

## Reference and scope

The reference is [reMs Lem at `3802cb04`](https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd).
Its [type equalities](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1425-L1496)
distinguish unification variables from rigid type names, check occurrences,
normalize heads and compare paths and argument counts. The Lean solver handles
the finite first-order equality problem **after** normalization. Lem also
solves numeric equations and class constraints. Syntactic equality here
cannot discharge those obligations. The proofs concern the Lean definitions
and give no equivalence theorem for the OCaml implementation.

## Build

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Inference.Unify.Thms +Silmaril.Logic.Lem.Inference.Unify.Tests'
```
