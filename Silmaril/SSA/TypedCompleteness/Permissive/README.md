# Neel Krishnaswami’s SSA — typed equations are independent of exit refinements

**Neel Krishnaswami** wrote *ssa-v2*, including the sequential rules,
(S8) and (C2) in `notes/lab-assertions.md` §§6.1 and 6.4. See the
[attribution and permission notice](../../../../NOTICES/KrishnaswamiSSA/README.md)
for revision `80df7eaef18731316a51ccf036a32b6eb662b033`. These new
Silmaril proofs use the unchanged rules and the
[sequential S8 theorem](../../../../docs/projects/compilers/ssa-sequential-exits.md).

## Change the exits of a derived equation

Given two real programs with partial typing derivations at input `P`
and refined exits `L`, [`change_exits`](Thms.lean) recovers their
equation there from an original derivation of their equation at **any**
refinement `K` of the same exit tree and the same input. There is no
subtyping premise between `L` and `K`. The programs may contain loops.
The equation at `K` can use all the original rules, including
replacement and ghost intermediates. No unrefined equation between
the two programs is required.

The name type is infinite with decidable equality. All derivations
use `Std.specs` and `HeapTypicality.effects`. Total typings can be
forgotten. The theorem keeps the input and both terms fixed. It
cannot construct the two required typings from semantic safety.

## Consequences for C2

* `typedC2_iff_freePost` proves the equivalence with
  [`FreePost`](Defs.lean). It suffices to prove typed completeness
  with one arrow, the universal exit assertion `⊤` and identity exit
  effect. The input is arbitrary.
* `failure_iff` characterizes a hypothetical counterexample. At this
  permissive exit both programs have original partial typings, the
  left contains allocation and nominal outcomes agree on all admitted
  owned heaps. Yet the equation would be underivable. Agreement
  still compares **both** the returned value and the heap.
* `based` proves the equation between real single-exit blocks when
  every admitted input contains a bounded admitted subheap. Compare
  bare outcomes just on these small inputs. Only the left block
  needs a one-live-name bound there. The final postcondition can
  be arbitrary if both programs type at it. In particular it need
  not survive disjoint heap extension.

The [proof of typed C2](../Complete/README.md) uses this reduction. The [unrestricted counterexample](../../AllocationFreshness/README.md)
lacks an endpoint typing. A proof in the extended vector table does
not suffice as the premise of `change_exits`.

## Proof and source correspondence

The [transport proof](../../../Proofs/SSA/TypedCompleteness/Permissive/Transport.lean)
adapts the one-round simulation used in S8. First weaken by a unit
parameter, which preserves support even for derivations using replacement.
Use the two programs as label bodies. Bind the first projection of a
product stoup and ignore the recursive label. In the square of
`Ref.Der.fixSim` (`lean/SSA/Ref/Sound.lean`) use the **given** equation
at permissive exits. The identity simulation is total and deterministic.
Type the two loop terms at the requested exits. S8's `lift_heap`
transports the λ_lab contractions (`lean/SSA/Lab/Eqv.lean`) on each side.

The [reduction](../../../Proofs/SSA/TypedCompleteness/Permissive/Reduction.lean)
uses the [refined label retraction](../README.md) for arbitrary exit trees.
For `based` the equation between blocks on small inputs comes from
the [original one-name rule](../../HeapTypicality/Blocks/Thms.lean).
Frame it with arbitrary remainders and restore the requested post.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.TypedCompleteness.Permissive.Thms
make check CHECK_TARGETS='+Silmaril.SSA.TypedCompleteness.Permissive.Thms'
```

Save as `PermissiveClient.lean` and run
`lake env lean -DautoImplicit=false -DwarningAsError=true PermissiveClient.lean`.

```lean
module
import Silmaril.SSA.TypedCompleteness.Permissive.Thms

open SSA SSA.Ref SSA.Std SSA.HeapTypicality SSA.TypedCompleteness
open Silmaril.SSA.AssertionCompleteness (realize)

example : TypedC2 ℕ ↔ Permissive.FreePost ℕ := Permissive.typedC2_iff_freePost

-- Prove an equation on a footprint and use it for larger inputs.
-- The target refinement need not be a framed refinement.
example {Γ : Ctx sig} {l : sig.LTy} {r s : Reg sig Γ l}
    {P C F : Assn (model ℕ) Γ} {L K : LTyR (model ℕ) Γ l}
    (cover : P.Entails (C.star F))
    (tr : Der (specs ℕ) (effects ℕ) (.reg .part L (realize (model ℕ) r) P Fx.none))
    (ts : Der (specs ℕ) (effects ℕ) (.reg .part L (realize (model ℕ) s) P Fx.none))
    (e : Der (specs ℕ) (effects ℕ)
      (.eqReg K (realize (model ℕ) r) (realize (model ℕ) s) C)) :
    Der (specs ℕ) (effects ℕ) (.eqReg L (realize (model ℕ) r) (realize (model ℕ) s) P) :=
  Permissive.change_exits tr ts ((e.frameEq F).conseqEq cover)

#print axioms SSA.TypedCompleteness.Permissive.change_exits
#print axioms SSA.TypedCompleteness.Permissive.failure_iff
```
