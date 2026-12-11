# Unbounded denotations across Forsp implementations

The [Elgot interpreter](../../ForspElgot/README.md) supplies
`ForspElgot.Interpretation A m` over the core carrier bundle.
Its `IterHom` changes the effect monad while keeping `A` fixed.
Here we change the carriers and storage **inside one lawful complete
Elgot monad**. We use the [implementation arrows](../README.md) and
the same interpreter throughout.

| Optional import under `Silmaril.Calculi.ForspImplementations.Elgot` | Use |
| --- | --- |
| [Defs](Defs.lean) | Bundled entry points and observation maps |
| [Thms](Thms.lean) | Handler squares, storage projection and implementation arrows |
| [Kleisli](Kleisli.lean) | Natural transformations on the implementation category |
| [Relational](Relational.lean) | Direct image for arbitrary primitive specifications in `SetM` |
| [Examples](Examples.lean) | Language extension followed by array realization, and a many-to-one map of branching outcomes |

## Entry points

For `I : Forsp.LawfulImplementation`, use `I.machine.elgot m` on
concrete storage or `I.portableElgot m` on list views. These embed the
existing total handler by `pure`. For an effectful handler,
use `ForspElgot.Interpretation A m` directly.

- `J.config c` denotes a configuration with arbitrary pending control
  and saved frames. Its type is `m A.Outcome`. Both success and failure
  carry the final store.
- `J.expression b` has type `ForspElgot.Computation A m A.Value`.
  This is the value computation in the state-and-exception monad over
  `m`. `J.eval b st` runs those two layers and returns
  `m A.ValueObservation`. A successful expression removes one value
  and keeps the residual stack. Empty success becomes underflow.
  Machine faults keep their own fault and store.

For example, an existing implementation arrow acts on any pair of
concrete stores with related views.

```lean
module
public import Silmaril.Calculi.ForspImplementations.Elgot.Kleisli

open CategoryTheory Silmaril.Elgot Silmaril.Calculi.Forsp
universe u

example {m : Type → Type u} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
    {I J : LawfulImplementation} (f : I ⟶ J) (b : I.machine.types.Value)
    (s : I.machine.types.Store) (t : J.machine.types.Store)
    (h : t.view id = f.map.store (s.view id)) :
    J.machine.types.viewValue <$> (J.machine.elgot m).eval (f.map.obj b) t =
      f.map.valueObservation <$> (I.machine.types.viewValue <$> (I.machine.elgot m).eval b s) :=
  LawfulImplementation.elgot_expression f b h
```

## Why the square commutes

1. On list storage, `Map.Respects` handles symbol equality, quote
   and allocation. `Map.CommutesM` says that the target handler at
   the mapped request equals the source effect with its reply mapped.
   `Respects.elgot_config` and `Respects.elgot_expression` need only
   these local obligations in addition to the monad and iteration laws.
2. `Interpretation.config_of_step` works for arbitrary bundles. It
   requires a one-step square and compatibility with classification
   into returns and recursive calls. Elgot naturality moves the exit
   map into the loop. Uniformity then changes its recursive state.
3. For lawful storage, `Interpretation.Projects` requires the same
   rules and equality of effects after projecting each reply. Its
   `config` and `expression` laws project the complete denotation.
   Extraction uses the stack's pop law. An implementation's
   `agrees` proof supplies this square for its embedded handler.

`LawfulImplementation.configSemantics m` and `valueSemantics m` are
natural transformations into `KleisliCat m`. Their input and output
functors act by pure reindexing. The `_view` theorems identify each
component with projected concrete execution on any representative.

## Limits and relational interpretation

For `A : Forsp.Model`, `A.elgot` interprets the primitive relation
in `SetM`. Preserving and lifting replies gives the handler square.
`Model.Hom.elgot_config` and `elgot_expression` give equality with
the direct image of the source result set. Injectivity of the output
map is unnecessary. By [relational adequacy](../../ForspElgot/Relational/Thms.lean),
these sets record finite terminal outcomes, including faults. A stuck
request or an infinite path contributes no outcome.

General Elgot iteration makes no least-solution claim. If open trees
use different event or reply types, first interpret them in a common
target and prove the handler square. No equality of those raw trees
or of hidden storage representations is assumed or asserted.

```sh
lake build --wfail +Silmaril.Calculi.ForspImplementations.Elgot.Examples +Silmaril.Calculi.ForspMaps.Examples
```
