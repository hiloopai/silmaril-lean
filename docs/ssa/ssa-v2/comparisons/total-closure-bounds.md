# When can a total read-only exit inspect the lockset?

[**Neel Krishnaswami**][notice] asks in *ssa-v2*,
`notes/concurrent/total-runs.md` §10.5 at
`60339516e2b6f1faa0aac140207081adfca4c53e`, whether compatibility
with held locks can replace independence of the exit lockset.
[His pointwise closure](../krishnaswami-total-closures.md)
allows extra witness names. These are independent Silmaril proofs
using that exact relation.

**Yes on the standard SC heap with fitting starts and the
`HeldInv` test below.** The invariant, frame and exit assertion
may all inspect locksets. Without any compatibility or independence
test, a single held lock refutes the inference even if the conclusion
uses hereditary closure.

## The test on the holding

Use [`SSA.Pool.TotalBounds.below_roInv_held`][api]. Assume W1
and that formula parts own no held locks. The standard heap
supplies `Heap.w1` and `thr_noHeld`. Give validity under
`SSA.Ref.scTotBelow`, a region effect on runs and a read-only grade.
At each input of the precondition **and** invariant, require

- A fitting observer start at the union of the supports of the
  environment and physical part.
- Either no obligation token, or an allowed ceiling and lockset
  satisfying [`HeldInv`][held]. Every held level must appear and
  **two distinct held locks must have different levels**. Extra
  recorded levels are allowed.

The strengthened post keeps the invariant and the same separating
frame. No test is imposed on that frame. The theorem leaves open
whether mere level coverage suffices when held levels coincide, and
what happens in models allowing held locks inside formula parts.

## Why the larger reservation works

The [earlier `Pointwise` test](uniform-total.md) chooses one tree
per holding **before** quantifying over reservations. The order
and total proof must hold at each reservation itself. In
Krishnaswami's `scTotBelow` the tree and the larger reservation
are chosen **after** the input reservation. Run validity is
required at the smaller one.

| Theorem in `SSA.Pool.TotalBounds` | Conclusion |
| --- | --- |
| `pointwise_below` | W1 alone takes the earlier witnesses to the author's closure. |
| `recover_below_held` | At the smaller reservation the subject refines a return whose post contains the original holding. |
| `below_iff_pointwise_held` | With the tests above and read-only refinement at every input, the two readings coincide. |
| `below_pointwise_held` | After invariant strengthening and framing, one return tree per resulting holding serves **all** its reservations. |

The proof first excludes refinement of bottom at the smaller
reservation. At the larger one, the earlier tracking theorem
recovers the original lockset by comparing the levels of held
locks and the remaining recorded levels. Uniqueness of a return
bound at a fitting start identifies the two results. This gives
no uniform tree across different holdings.

## Two standard heap programs

**Fork and join (G1).** In Silmaril’s
[formalization of Krishnaswami’s example](total-invariant-on-runs.md),
the child returns the zero cell to a join whose contract allows
arbitrary contents. The wide exit in this formalization also
fixes the empty lockset. [`pre_fits` and `strengthened_below`][examples]
in `SSA.RunEffects.TotalInvariant` cover every admitted holding.
The exact zero post holds under both closures and still fails
threadwise totality. The [client][client] `forkJoin` exhibits
a complete execution with that cell for every address.

**One held lock (§10.5(i)).** At ceiling 1 the input omits the
held level 0. Returning immediately refines releasing and
reacquiring the lock. The upper tree's exit records 0. Keeping
the entry assertion as invariant makes the exit post empty.
`SSA.Pool.TotalBounds.Example.closure_counterexample` checks a
fitting start for every admitted input and reservation, pointwise
validity and all run effects. Both strengthened closures fail.
This uses the [earlier lock program](uniform-total.md) and
matches the mechanism of Krishnaswami's first example. It does
not establish his second example with a lockset-free invariant.

These are semantic inferences. The proofs add no typing rule and
do not use a scheduler theorem for hereditary closure.

```sh
m=Silmaril.SSA.TotalClosureBounds.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.KrishnaswamiTotalClosures.Thms +Silmaril.SSA.UniformTotal.Thms"
for t in total-closure-bounds total-closures uniform-total; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "tests/ssa/$t/Client.lean"
done
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 TotalClosureBounds
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/TotalClosureBounds/Invariant/Thms.lean
[held]: ../../../../Silmaril/SSA/Krishnaswami/Thread/Held/Defs.lean
[examples]: ../../../../Silmaril/SSA/TotalClosureBounds/Examples/Thms.lean
[client]: ../../../../tests/ssa/total-closure-bounds/Client.lean
