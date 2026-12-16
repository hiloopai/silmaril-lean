# Neel Krishnaswami’s SSA — multiple exits and unbounded inputs in C2

**Neel Krishnaswami** wrote *ssa-v2*, including the calculus, its heap
semantics and conjecture C2 in `notes/lab-assertions.md` §6.4. See the
[attribution and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md)
for revision `80df7eaef18731316a51ccf036a32b6eb662b033` and the
[public port guide](../../../docs/ssa/guides/ssa-krishnaswami.md).
The dispatcher, footprint results, examples and proofs here are new Silmaril
work. The pinned sources and rule tables are unchanged.

## What follows from validity?

[C2](../AssertionCompleteness/Targets/Defs.lean) asks for a derivation of an
equation **between the given terms**. In the standard model `EqReg` requires
both safety typings and equality of nominal outcomes in every external frame.
A heap is a finite map. “Unbounded” means that the precondition can admit
arbitrarily large *owned* heaps. External frames are unrestricted throughout.

| Programs and assumptions | Conclusion |
| --- | --- |
| Tagged blocks in dispatch form, bounded input, arbitrary exit assertions | A single derivation of the given equation by [`routed_iff`](Routed/Thms.lean). |
| Same form, bounded minimal inputs, upward exit assertions | A single derivation by `routed_based_iff`. The whole input can be arbitrarily large. |
| Same form, inputs covered by bounded safe cores and a frame, with a compatible postcondition | A single derivation by `routed_cover_iff`. The core can be inadmissible on its own. |
| Same form, arbitrary precondition and posts | [`all_sizes_iff`](Thms.lean) gives a derivation at **each** size bound. |
| Arbitrary real loop-free heap regions, arbitrary precondition and posts | [`bare_iff`](Thms.lean) characterizes semantic validity on the original syntax. `represented_sizes` gives size-indexed derivations on a fixed pair of real representatives. |

The derivations in the table use
[`VectorTypicality.vectorSpecs`](../VectorTypicality/README.md), whose
additional instance of vector replacement is proved sound. Use
`pinned_routed_iff` or [`pinned_complete`](Blocks/Thms.lean) followed
by `route_der` for `Std.specs`, the original equation table. These
require at most one private name surviving in the *left* result and
heap on the small inputs or cores. The old and extended calculi both
use `HeapTypicality.effects` and semantic assertion entailment.

## How to apply the results

Import `Silmaril.SSA.FootprintCompleteness.Thms`. The namespace is
`SSA.FootprintCompleteness`. The following steps correspond to the
label syntax, frame rule and nominal locality results of the pinned text.

1. **Keep the tag.** In [`Dispatch`](Dispatch/Defs.lean), `l.erase`
   turns a product of labels into a sum of data types. A nested sum
   records the path to a leaf and its payload. The empty label has
   no value. `packed L` looks up the selected post with `LTyR.at`.
   `route l r` binds a real dispatcher to a block returning that sum.
   [`route_den`](Dispatch/Thms.lean) gives tree equality.
   `typed_dispatcher` and `route_der` use the original typing and
   stoup-let congruence rules, for any instance table and any leaf effects.
2. **Bound the part that matters.** [`Based k P`](Defs.lean) means every
   input contains an admissible subheap of at most `k` cells at the
   same environment. [`based_iff_minimal`](Basis/Thms.lean) characterizes
   this by a uniform size bound on inclusion-minimal admissible inputs.
   `based_star_top` handles the upward closure of any named assertion.
   `Upward (packed L)` allows adding disjoint cells at each exit.
3. **Alternatively, specify the frame.** Supply a bounded core assertion
   `C` (equivalently `Named C`), a frame `F` and a left core post `V`
   with `P ⊢ C * F` and `V * F.wk ⊢ packed L`. Check
   [`LocalPost`](../HeapTypicality/Blocks/Defs.lean) for the left block
   and bare safety for the right on `C`. [`cover_complete`](Blocks/Thms.lean)
   needs outcome equality only on the full, unframed inputs in `P`.
   The proof removes cores that occur in no input, reflects equality
   back to each remaining core, derives the core equation and applies
   the pinned frame and consequence rules.

The reflection step uses [`frame_iff`](Cancellation/Thms.lean) and
[`LocalOutcomes`](../LocalOutcomes/Thms.lean), corresponding to M12
in `notes/lab-assertions-theory.md`. Two safe computations local at
the same core agree on one compatible extension iff they agree on
every other one. The proof moves fresh representatives, cancels the
unchanged frame and transfers possible divergence separately.
It permits empty exit sets and nondeterminism. Locality on the core
is essential to this argument.

## What holds for the original syntax?

[`flatten`](Flatten/Thms.lean) handles all of `heapStraight`, including
nested labels, pairs, projections, lambdas and stoup lets. It splices
continuations into leaves, shifts variables under binders and yields
one real tagged block with the same execution tree at every environment.
This fragment admits read, write, allocate and free. It excludes
recursion, scheduler choice and ghost instructions.

For `bare_iff`, check left safety on each owned input, the selected post
on each left exit with binders fresh for the environment, and equality
of the two nominal outcomes there. This recovers both framed typings
and agreement. `represented_sizes` chooses representatives independently
of the size bound, the exit contracts and the precondition.

Two steps toward general syntactic C2 remain open here. Tree equality
does not supply a `Der` connecting arbitrary source syntax to dispatch
form. A family of derivations on `small k P` does not supply one
derivation on `P`. The results give neither a decision procedure nor a
proof that general C2 fails.

## Examples and obstructions

The [programs](Examples/Defs.lean) and [proofs](Examples/Thms.lean) use
standard heap actions and the original SSA label syntax.

* `allocate_case` moves allocation across a branch. `allocate_runs`
  witnesses actual exits returning the new cell at the selected label.
  Both labels are reachable. The input can require exactly `n + 1`
  owned cells. `no_basis` and `not_named` rule out a bounded admissible
  core and a single ghost naming the whole input. The derivation in
  `Std.specs` uses the empty core, keeping the exact size in the frame.
* `tag_observable` separates jumps to different labels carrying the
  same value on the same heap, whenever the precondition is inhabited.
* `cutoff_iff` fixes two programs, one always going left and the other
  following a flag. Both posts accept every heap. `threshold k` admits
  all left inputs and requires more than `k` cells for the right flag.
  `threshold_inputs` proves upward closure and inhabitation for every
  environment. The pinned calculus derives the size-`j` restriction
  exactly when `j ≤ k`. By `cutoff_invalid` the full equation is false.
  Thus no cutoff based only on the programs and exit interface works
  uniformly over preconditions, even for pure jumps.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.FootprintCompleteness.Thms +Silmaril.SSA.FootprintCompleteness.Examples.Thms
make check CHECK_TARGETS='+Silmaril.SSA.FootprintCompleteness.Thms +Silmaril.SSA.FootprintCompleteness.Examples.Thms'
```

Save the following as `Client.lean` and run
`lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean`.

```lean
module
import Silmaril.SSA.FootprintCompleteness.Examples.Thms

open SSA SSA.Ref SSA.Std SSA.HeapTypicality SSA.VectorTypicality
open SSA.FootprintCompleteness
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

-- Cover an arbitrary extra heap by starting with a named assertion.
example {C : Assn (model N) Γ} {L : LTyR (model N) Γ l}
    {r s : RTm (model N) Γ (.arr l.erase) .reg} {d n e m : ℕ}
    (hr : Block l.erase d n r) (hs : Block l.erase e m s)
    (hc : Named C) (hu : Upward (packed L))
    (h : EqReg L (route l r) (route l s) (C.star .top)) :
    Der (vectorSpecs N) (effects N)
      (.eqReg L (route l r) (route l s) (C.star .top)) := by
  obtain ⟨k, hk⟩ := based_star_top hc
  exact (routed_based_iff hr hs hk hu).mp h

open SSA.FootprintCompleteness.Example

-- Even the vector rule cannot derive this invalid equation.
example (k : ℕ) :
    ¬ Der (vectorSpecs N) (effects N) (.eqReg units
      (route unitExits (realize (model N) alwaysLeft))
      (route unitExits (realize (model N) byFlag)) (threshold k)) :=
  fun h => cutoff_invalid k (SSA.VectorTypicality.sound h)

#print axioms SSA.FootprintCompleteness.allocate_case
#print axioms SSA.FootprintCompleteness.routed_cover_iff
#print axioms SSA.FootprintCompleteness.bare_iff
#print axioms SSA.FootprintCompleteness.cutoff_iff
```
