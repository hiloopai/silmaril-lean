# Rank-one type inference for Lem

[Executable API](../../../Silmaril/Logic/Lem/Inference/Defs.lean) ·
[Theorems](../../../Silmaril/Logic/Lem/Inference/Thms.lean) ·
[Examples and regressions](../../../Silmaril/Logic/Lem/Inference/Tests.lean)

Inference fills in missing type arguments and lambda domains between
[Lem surface syntax](lem-surface.md) and [Core type recovery](lem-core.md).
It accepts **resolved, scoped expressions over unconstrained global schemes**.
Three entry points serve different callers.

| Call | Successful result |
| --- | --- |
| `infer Γ e` or `infer Γ e (some a)` | A principal type pattern and a way to reconstruct all linked elaborations, including ambiguous ones |
| `check Γ e a` | The unique intrinsic `Core.Term F Γ a` |
| `generalize e` | A principal `Core.Scheme` and its closed intrinsic body, ready for `Core.Definitions` |

All three return `Option`. To distinguish ambiguity from a type error after
`check` fails, run `infer Γ e (some a)`. Success means that some missing
type arguments or domains are still undetermined.

```lean
module

import Silmaril.Logic.Lem.Inference.Thms
import Silmaril.Logic.Lem.Core.Library.Defs
meta import Silmaril.Logic.Lem.Inference.Defs
meta import Silmaril.Logic.Lem.Core.Library.Defs

open Silmaril.Logic.Lem

-- let test x = x :: []
private def singleton : Inference.Expr Core.Lists.fragment 0 :=
  .lam (.app (.app (.global Core.Lists.Sym.cons) (.var 0)) (.global Core.Lists.Sym.nil))

#guard (Inference.generalize singleton).map Sigma.fst ==
  some ⟨1, .arr (.param 0) (.list (.param 0))⟩
#guard (Inference.check (n := 0) Fin.elim0 singleton (.arr .bool (.list .bool))).isSome
```

## Interface to a source elaborator

1. Resolve [surface identifiers](../../../Silmaril/Logic/Lem/Surface/Syntax/Defs.lean)
   under the source scopes and target rules. Emit `Expr.var i` for a local
   (`0` is the nearest binder), or `Expr.global sym` with the declaration's
   original identity `sym : F.Const s`. Keep source spans in the caller.
2. For unannotated variable patterns, nest `Expr.lam` in source order.
   Preserve application order with `Expr.app`. A Boolean gives `Expr.bool`.
   Lower a simple nonrecursive local binding with `Expr.letIn rhs body`.
   This abbreviates `(fun x -> body) rhs`, with the binder in scope only in
   the body. Other constructs require separate lowering. In particular,
   **do not drop** source annotations, class obligations or length constraints.
3. For a resolved top-level signature `s`, use `check Fin.elim0 e s.body`.
   The signature's `s.arity` parameters are rigid. Without a signature,
   `generalize e` quantifies the remaining variables of the result in order
   of first occurrence. Each use of the resulting global gets a new instance.
   A local let or lambda shares one monotype across all uses.
4. For a larger constraint problem, `generate Γ start e` accepts a context
   of patterns. Keep existing flexible indices below `start`. Use
   `g.next` for the next allocation and append extra equations to
   `g.constraints`. The generator allocates a block per global in scheme
   order, one domain per lambda and one result per application. The latter
   equates the function type to the arrow from the argument to the result.
   `instantiate_fresh`, `generate_scoped` and `generate_link_congr` certify
   the bounds. `generate_typed` needs only satisfaction of the generated
   equalities under the chosen assignment.

The Core adapter compares built-in heads, rigid parameters and saturated
`Core.Ty.named` families. The latter compare the entire `Core.TypeCtor`
and evaluated numeric arguments before unifying the type arguments.
No interpretation of the families is required for inference.

## Correctness and ambiguity

`forget` deletes only lambda domains and global type arguments from
`Core.Linked`. Every law below refers to Core's independent typing rules
or its intrinsic terms. The input fragment and resolved names are arbitrary.

- `infer_isSome_iff` characterizes success by existence of a well-typed
  linked elaboration with that input and, when supplied, that result type.
- Given success, `infer_principal` characterizes **every** such pair of
  linked term and type by an assignment `ρ : Nat → Core.Ty n`. Use
  `p.link Core.Ty.param ρ` and `Pattern.decode Core.Ty.param ρ p.type`.
  `infer_sound` also allows specialization of the enclosing signature.
- `Result.link_eq_iff` says two assignments give the same elaboration exactly
  when they agree on `p.residuals`. `check_eq_some_iff` characterizes
  success by erasure to the input and uniqueness at the requested type.
- `infer_closed_principal` and `scheme_principal` cover **any** number of
  enclosing parameters from one inference run on a closed expression.
  `generalize_isSome_iff` requires typability and at most one elaboration
  at each ground type. `generalize_forget` identifies the returned body.
  `generalize_principal` and `generalize_check_iff` characterize all possible
  result types as simultaneous instances of the returned scheme.

For example, `(fun x -> true) []` has principal result `bool`. Its result
does not determine the element type of the empty list. `infer` exposes
that freedom. Both declaration APIs reject it. The total assignments used
internally by `check` and `generalize` have a Boolean fallback outside their
domain. The guards and `Result.link_eq_iff` make that fallback unobservable.
These guarantees apply to resolved Core syntax. They do not prove name
resolution, equivalence to the upstream tool or soundness of an entire file.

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

Upstream [constant instantiation](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L993-L1012)
freshens parameters and substitutes into the type, class predicates and
length constraints. [Local lookup and application](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1196-L1274)
use a shared lexical type and an arrow equation.
[Local lets](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1337-L1341)
extend that environment. At the declaration boundary Lem
[applies specifications](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1772-L1795),
[generalizes leftover variables and solves constraints](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1845-L1913)
and [checks for free variables in the body](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L721-L737).
Our uniqueness criterion includes every explicit global argument, even an
unused scheme parameter. No claim is made about identical ambiguity decisions
or parameter numbering outside the examples below.

In particular, a [source numeral](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L915-L921)
adds a class obligation. A resolved `Core.Data.Sym.numeral` already has type
`nat`. A caller must discharge class, overload and arithmetic obligations
separately or reject the source construct. The [class backend](lem-classes.md)
reuses the inferred global arguments to select instances and insert Core
dictionaries. Recursive groups, type aliases, patterns and source-level
polymorphic annotations also need separate treatment.

## Reference examples

The regression module constructs the resolved inputs directly. These twelve
source cases were also checked with the pinned OCaml binary. For each row
put the indicated declarations in a separate file. Build with `make bin/lem`
in the pinned checkout and run `LEMLIB="$PWD/library" bin/lem -print_env case.lem`.
Separate declarations on successive lines.

| Lem source | Outcome |
| --- | --- |
| `let test x = x` | `forall 'a. 'a -> 'a` |
| `let test f x = f x` | `forall 'a 'b. ('a -> 'b) -> 'a -> 'b` |
| `let id x = x` then `let test = id id true` | `bool` |
| `let test = ([true], [[false]])` | `list bool * list (list bool)` |
| `let test = let id x = x in id true` | `bool` |
| `val test : forall 'a. 'a -> 'a` then `let test x = x` | Accepted |
| `let test x = x x` | Occurs check |
| `let test = true false` | Rigid clash |
| `let test = let id x = x in id id true` | Occurs check |
| `let test = let id x = x in (id true, id [false])` | Rigid clash |
| `val test : forall 'a. 'a -> 'a` then `let test x = true` | Rigid clash |
| `let test = (fun x -> true) []` | Ambiguous body |

## Build

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Inference.Thms +Silmaril.Logic.Lem.Inference.Tests +Silmaril.Logic.Lem.Inference.Unify.Tests'
```
