# Neel Krishnaswami’s sequential S8 on the standard heap

**Every λ_lab equation lifts in the pinned sequential assertion calculus
at the same input and exits as a single typing of either endpoint.**
This includes pure loop uniformity, allocation in both programs,
restrictive assertions and arbitrary exit promises. It covers two total
typings as well as two partial typings. The effect algebra for the
conclusion is specified below.

Neel Krishnaswami wrote *ssa-v2*, its calculi, Lean proofs and notes.
This guide concerns (S8) in `notes/lab-assertions.md` §6.1 at revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [attribution and third-party notices](../../../NOTICES/KrishnaswamiSSA/README.md).
The lifting proofs and example here are new Silmaril contributions.
The [pinned rules](../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean)
and upstream proofs are unchanged.

## Statement and effects

Import [`Silmaril.SSA.RestrictiveExits.Sequential.Thms`](../../../Silmaril/SSA/RestrictiveExits/Sequential/Thms.lean).
The namespace is `Silmaril.SSA.RestrictiveExits.Sequential`.
For names in any infinite type with decidable equality, use
`SSA.Std.model` and `SSA.Std.specs` from `lean/SSA/Std/Specs.lean`.
These have read, write, free, allocation and scheduler choice, with no
region axioms.

* `lift_heap` takes `SSA.LEqv u v` from `lean/SSA/Lab/Eqv.lean` and one
  `Typed` proof for `u`. It returns `SSA.Ref.Der` of `.eqReg` or `.eqLab`
  for the two embedded terms. Use symmetry to start from `v`.
* `heap_two_sided` states S8 as `Lifts` for any two modes. Region
  grades may differ. For labels the common input includes its promises.
  The equation has no mode or region grade. No restrictions are placed
  on the intermediate terms of the λ_lab proof.
* `rewrite_partial` types the new region in partial mode at the original
  grade. `rewrite_lab` restores all original promises for a partial
  label. `rewrite_reg` takes a second typing and returns the equation
  and the target typing at the source grade **in the target’s own mode**.
  Thus two total typings yield a total rewrite. The argument uses
  `eqEffectReg` or `eqEffectLab`, with forgetting on the source if needed.
  It does not infer a total typing of the target from the equation.
* `inline_after` removes the block call `(λx. r) x` immediately after
  any heap instruction. The body may use the new value and ambient
  variables, contain loops, or allocate again.

The standard **specifications** do not choose an effect algebra.
`lift_heap` concludes in [`SSA.HeapTypicality.effects`](../../../Silmaril/SSA/HeapTypicality/Blocks/Defs.lean),
with constant grades `Fx`, conjunction for composition and branch join,
and `Fx.none` for the unconstrained grade. Extraction accepts any input
`EffAlg`. To conclude in another algebra use `lift_standard` with

* `SSA.BaseStructure.EffectSubst` for grade substitution compatible with
  weakening, predicates, order and constructors,
* `SSA.BaseStructure.OrderLaws` for a reflexive, transitive order that
  respects consequence and has the unit as a lower bound,
* `SSA.Conservativity.Sequential.Grades` for a pure unit, stable unit
  and bound under weakening, and the branch and action bounds.

`heapSubst`, `heap_order` and `heap_grades` discharge these obligations
for the displayed heap algebra. The laws are sufficient. Necessity is
not claimed. Grade-preserving corollaries use the same algebra at both
ends.

## Why ordinary action congruence is insufficient

In `lean/SSA/Ref/Sound.lean`, `Der.opFresh` can assume the result is
fresh for the environment. `Der.congOp` uses the ordinary separated
postcondition. For example, let the environment hold a reserved
location `a` and start on the empty heap. Allocate a zero and return
its key `b`. Require **exactly** the singleton heap `b ↦ 0` and
`b ≠ a`. Both the direct and block-routed programs have total typings.
The exit is inhabited for every `a`, witnessed by `a + 1`.

The ordinary post admits `b = a`. `Reserved.no_raw_eq` uses pinned
soundness to exclude even a reflexive equation for the direct jump at
that post. `Reserved.needs_fresh` shows every typing of every
λ_lab-equivalent region at these refinements needs `opFresh` in its
rule set. This refutes eliminating freshness from the typing, even
with two total endpoints. `Reserved.inline_block` proves the equation
at the original allocation boundary.

## How the proof keeps restrictive exits

1. [`wp` and `Admits`](../../../Silmaril/SSA/RestrictiveExits/Sequential/Defs.lean)
   calculate preconditions backwards. Each action splits off a footprint,
   picks a specification parameter and a value of a fixed ghost sort
   `B`, then checks every separated post avoiding that value’s support
   when the action is fresh. Loops use greatest fixed points.
   `wp_equal` covers all of `LEqv`. A pure simulation acts by preimage
   on assertions, and direct image transports a postfixed point across
   the commuting square.
2. `admits` extracts one such sort from either mode of typing, including
   total loops and effect transfer. For `roInv`, sequential machine
   soundness and the [finite map of live cells](ssa-allocating-exits.md)
   recover exact heap restoration on returns. Existential ghost binding
   reconstructs partial typings. `reg_iff` gives an exact test for
   partial region typability at some grade.
3. At sort `.unit` there is no additional exclusion. `lift_unit`
   replays equations using principal intermediate refinements. For
   action congruence it factors the instruction through a block and
   applies ordinary congruence to a substitution-stable β step.
   Pure uniformity uses `Der.fixSim` with a total pure simulation.
   `lift_outside` needs no unit test when the path omits action congruence.
4. [`Loose`](../../../Silmaril/Proofs/SSA/RestrictiveExits/Sequential/Loose.lean)
   transports the backwards calculation to unit **at unrestricted exits**.
   The finite map is injective on live keys. For each abstract allocation,
   extend it from a concrete key outside its domain, the live heap and
   the ghost support. The abstract key may alias a dangling pointer.
   The pinned pure operations preserve the relation. The image of a loop
   invariant allows further extensions of the map.
5. [`Tighten`](../../../Silmaril/Proofs/SSA/RestrictiveExits/Sequential/Tighten.lean)
   wraps a label in a loop whose body selects the external exit and
   never recurs. In `fixSim`, the one-round typings and the commuting
   square use the permissive exit refinement `K`. The two whole-loop
   typings use the requested refinement `L`. The simulation is the
   total identity with effect `Fx.one`. Unfolding, projection and stoup
   β remove the wrappers at `L`. A unit-argument block does the same
   for regions. No exit assertion has to survive identification of names.

For other models `lift_auxiliary` exposes step 5. It asks for two
backwards inclusions on the **same source** and input, one at the
requested exits with ghost sort `B`, one at any auxiliary exits with
unit. Neither premise asks for an equation or an annotated derivation.
For the standard heap `equation_of_admits` needs just the first inclusion.

## Reproduce

```sh
t=Silmaril.SSA.RestrictiveExits.Sequential.Examples
lake build --wfail +$t
make check CHECK_TARGETS="+$t"
lake env leanchecker --fresh "$t"
```

Save the following as `SequentialClient.lean` and run
`lake env lean -DwarningAsError=true SequentialClient.lean`.

```lean
import Silmaril.SSA.RestrictiveExits.Sequential.Examples

open SSA SSA.Ref SSA.Std
open SSA.Conservativity.Sequential (embed)
open SSA.HeapTypicality (effects)
open Silmaril.SSA.RestrictiveExits.Sequential
open Silmaril.SSA.RestrictiveExits.Sequential.Reserved

example : Lifts (specs ℕ) (effects ℕ) .part .part := heap_two_sided
example : Lifts (specs ℕ) (effects ℕ) .tot .tot := heap_two_sided

example : Der (specs ℕ) (effects ℕ)
    (.eqReg exit (embed (model ℕ) routed) (embed (model ℕ) direct) .emp) :=
  (rewrite_reg calculation routed_total direct_total).1

example : Der (specs ℕ) (effects ℕ)
    (.reg .part exit (embed (model ℕ) direct) .emp Fx.detNb) :=
  rewrite_partial calculation routed_total

example (a : ℕ) : ∃ b h, h ∈ freshCell.sat (((), a), b) := inhabited a

#print axioms lift_heap
#print axioms rewrite_partial
#print axioms Reserved.no_raw_eq
```

## Scope

This settles endpoint lifting at arbitrary refinements for the standard
sequential instance left open in the [conservativity guide](ssa-conservativity.md#the-sequential-calculus-includes-uniformity).
The syntax is real `SSA.LTm` embedded by
`SSA.Conservativity.Sequential.embed`. The backwards test overapproximates
additional `RTm` constructors only for the typing induction. It makes no
completeness claim for arbitrary ghost code. Arbitrary specifications,
effect algebras without the stated structure, and transfer of total
typability from one endpoint remain outside the result.
The [threaded result](ssa-allocating-exits.md) concerns a separate
judgement and a smaller unrefined equational theory.
