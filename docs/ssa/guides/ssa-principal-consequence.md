# Can the ideal model refute a monadically valid unconditional rewrite?

**No.** Every equation refuted by the background of the
[one-premise example](ssa-finite-consequence.md) has a monadic
countermodel on the same Set base and signature. This applies to
every interpretation on that background, even with infinitely many
sorts or instructions. It covers open equations, loops and
non-injective signature links. It does not require a finite sort.

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)
wrote the original calculi, relational semantics, indexed Elgot laws
and compiler translations in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See `notes/proofs.md`
§§1, 3, 5 and `lean/SSA/{Model/Rel,Model/Transport,Iter/Sem,Trans/Denot}.lean`.
The ideal model, its principal restriction and the transport argument
are new Silmaril work.

## Constructing a countermodel

In the ideal model a computation records possible returns at each
input and which sets of inputs are small. For each effectful
instruction choose one small set U. Keep its returns and declare
precisely the subsets of U small. The resulting ideal is principal.
Every indexed operation preserves principality. For a loop, each
reachable state comes from a finite path from some initial state.
This proves the singleton criterion for smallness of the whole loop.

Principal computations returning A are represented by `Set A × Prop`.
At each input the proposition says whether its singleton is small.
The [Kleisli image construction](ssa-kleisli-image.md) supplies the
strong Elgot monad, including iteration, on these same objects.
`realizeAt` retains the given sort assignment and every pure map
literally. Only the effectful instructions are reinterpreted.

Order the choices of U by inclusion at every instruction. Pairwise
union gives a common upper bound. Each test on a fixed input set
eventually gives the original answer. If the set is small, include
it in the bound. Otherwise no bound contains it. Through sequencing
and feedback the sets to test can be infinite, but they depend only
on the unchanged return relations. Thus the test of a loop on a
fixed set reduces to **one** test of its body on all reachable states.

## What survives

Import [Principal.Thms](../../../Silmaril/SSA/FiniteConsequence/Principal/Thms.lean).

* `evaluate` proves exact return agreement and eventual agreement
  for each input set. `distinguish` preserves a failed equation for
  every sufficiently large choice. One differing test suffices.
* `eventually_refutes` inlines a linked equation and constructs
  countermodels in the original ambient signature. `valid` gives
  the implication from premise-free monadic validity.
* `label_refutes`, `lexical_refutes`, `anf_refutes`, `strict_refutes`
  and `program_refutes` cover arbitrary equations in each language
  via Krishnaswami's translations.

A true equation can require infinitely many simultaneous tests.
[The client](../../../Silmaril/SSA/FiniteConsequence/Principal/Checks.lean)
shows that preserving the failure of the loop rewrite necessarily
loses the invariant. The result gives neither premise preservation
nor a construction for arbitrary indexed Elgot Freyd backgrounds.

```lean
module

import Silmaril.SSA.FiniteConsequence.Principal.Thms
import Silmaril.SSA.FiniteConsequence.Separation

/-! # Clients at the unchanged signature of the one-premise example -/

open Filter Silmaril.SSA.SameBaseConsequence.Orbit
open Silmaril.SSA.FiniteConsequence Freeze Principal

universe u

example (p : Silmaril.SSA.CalculusInstitution.Sentence
    (Silmaril.SSA.CalculusInstitution.direct .imp) signature)
    (h : (monadic (Type u)).Entails ∅ p) : (categorical (Type u)).Sat witness p :=
  valid witness.interp p h
```

```sh
lake --wfail build +Silmaril.SSA.FiniteConsequence.Principal.Checks
make check CHECK_TARGETS=+Silmaril.SSA.FiniteConsequence.Principal.Checks
lake env leanchecker --fresh Silmaril.SSA.FiniteConsequence.Principal.Checks
```
