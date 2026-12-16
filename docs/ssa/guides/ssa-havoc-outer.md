# Which outer laws could prove the havoc comparisons?

**Neel Krishnaswami**, *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [notice](../../../NOTICES/KrishnaswamiSSA/README.md)
for authorship and third-party credits. These are new Silmaril proofs
about `notes/concurrent/equations.md` §§4.8 and 4.12.
The pinned rules and proofs are unchanged.

**At least one of fork–join, fork–first and newlock–destroy is
necessary.** Even whole-lock cancellation together with all eleven
exchanges fails to prove the negative entries of the
[inner response table](ssa-havoc-independence.md#exact-comparison).
This is a necessary condition on an equational proof. It leaves
unrestricted derivability with the outer flag open.

## Scope of the selection

Use `Silmaril.SSA.RestrictiveExits.Outer.Der` with the original
`Std.specs`, `Std.eff` and `Std.ax`. Its parameter selects
outer law schemas in `lean/SSA/Conc/EqLaw.lean`. It retains
**every** typing, inner equation, structural rule and congruence.
In particular there is no restriction on the syntax of an
intermediate term. [`all_iff`](../../../Silmaril/SSA/RestrictiveExits/Outer/Thms.lean)
recovers exactly `CDer` when every schema is allowed.

[`withoutCreation`](../../../Silmaril/SSA/RestrictiveExits/RefillOuter/Defs.lean)
admits `forkFork`, `forkPast`, `joinJoin`, all seven detach
exchanges, `acquireAcquire` and `acquireRelease`.
The [public theorems](../../../Silmaril/SSA/RestrictiveExits/RefillOuter/Thms.lean)
use the namespace `SSA.HavocIndependence`.

| Theorem | What it proves |
| --- | --- |
| `outer_no_exchange` | This selection cannot exchange havoc with choice or a write from 0 to 1, even with one reset cell. It also fails the additional exchange test across free. |
| `outer_no_past` | A pair of named cells defeats absorption across choice, changing write or free. |
| `needs_creation` | Any sufficient selection must admit at least one of the three omitted schemas. |
| `outer_past_iff` | For either test size and any smaller selection, absorption holds exactly for the single cell. |

The negative statements quantify over **all exit refinements of
the response type**. `typed`, `inhabited` and `semantics` cover
the same inputs and programs as in the inner proof. L1 asserts
validity, already proved for both placements specified in the text.
Free exchange is outside §4.8.

## Why whole-lock cancellation does not help here

The [exchange test for scheduler loops](ssa-heap-exchanges.md)
excludes four cancellations. The fourth, `acquireRelease`, requires
an obligation token. These response tests need no obligation token.

The [proof](../../../Silmaril/Proofs/SSA/RestrictiveExits/RefillOuter)
restricts just the observations of outer equations to an ambient
part with obligation component `Obs.none`. The fixed frame can
contain any compatible tokens. All typings keep their full meaning
in the recorded heap test. Splitting or restoring a frame preserves
the ambient obligation, and ordinary test steps never change it.
An obligation token cannot be a factor of `Obs.none`, so the
whole-lock law has no input at such a test point. Fork-past uses
the total local prefix to reach a mark. A test already stopped
by a thread operation never inspects the continuation.

The three remaining cancellations can each replace a term starting
with a thread or lock operation by one that need not start that way.
The argument therefore does not exclude them. It gives no claim
that one, or all three together, suffice.

## Reproduce

Save the following as `OuterClient.lean`. The
[extended client](../../../Silmaril/SSA/RestrictiveExits/RefillOuter/Examples.lean)
also instantiates `needs_creation`.

```lean
module
import Silmaril.SSA.RestrictiveExits.RefillOuter.Thms
open SSA SSA.Ref SSA.Std SSA.HavocIndependence Silmaril.SSA.RestrictiveExits.Outer
open scoped ProdAlg

example (n : Size) (a : Instruction) :
    Der (specs ℕ) (eff ℕ) (ax ℕ) withoutCreation
      (.eqReg true (exit n a) (program n a .both) (program n a .after) (entry n a)) ↔ n = .one :=
  outer_past_iff (fun _ => id) n a

#print axioms SSA.HavocIndependence.needs_creation
```

```sh
t=Silmaril.SSA.RestrictiveExits.RefillOuter.Examples
lake build --wfail +$t
lake env lean -DwarningAsError=true -DautoImplicit=false OuterClient.lean
lake env leanchecker --fresh "$t"
make check CHECK_TARGETS="+$t"
```
