# What a derived SC heap equation guarantees

**Every derived region or label equation in the standard calculus gives
fault-free agreement in every closing program typed on runs.** Either
equation flag and any selection of the published rules are allowed.

The scheduler can return exactly the same nominal results on both
sides, with the same final worlds. Possible divergence agrees, as
does possible deadlock. This is a comparison of sets of outcomes.
It makes no promise that every schedule terminates.

## Use the theorem

Import [`Silmaril.SSA.StandardClosedRuns.Thms`][root]. In
`SSA.StandardClosedRuns`, use `observe (region d) test frame`
or `observe (label d) test frame`.

* `d` is a `SSA.RunOrder.Ref.CDerOn` derivation using the standard
  specifications, effects and axioms. For `CDer`, pass `d.toOn`.
* `test` is a [`SSA.V4b3f8f5b.SC.Pool.HoledRuns` derivation][holes]
  with a non-stopping main, arbitrary return post and initially empty
  thread tokens. A label’s incoming value may vary on each call.
* `frame` proves that the owned heap and surrounding heap join to
  the initial whole heap. No additional support bounds are needed.

The [result][result] has fields `.left` and `.right` excluding faults,
`.exitsTo o`, `.diverges` and `.blocked`. By `agreement_iff` this
is exactly equality of `outPlus` together with exclusion of a fault
on one side. Equality alone would allow two faults.

### A heap with a live cell

Krishnaswami’s `prog3` allocates seven, reads it, frees the cell and
returns the value. The surrounding heap can contain names unknown to
the closing test. The only outcome has **no visible private name**.

```lean
module
import Silmaril.SSA.StandardClosedRuns.Thms

open SSA SSA.Nom SSA.Designated.SC.Std

example (l : ℕ) :
    let w := Heap.single l (Val.num 42)
    (model ℕ).Mt.withSched.outPlus (run (St.init ((prog3 (𝔸 := ℕ)).den ()).forget)) w =
      some {some (some (Res.mk ∅ (Val.num 7, w)))} :=
  StandardClosedRuns.prog3_outPlus _
```

The [proof][alloc] tests `prog3_context` at a single hole, from an
empty owned heap and reservation, and evaluates the direct exit.
The [client][client] also uses the outer fork/join equation of (G1)
and a label projection.

## Two routes to a closing test

[**Neel Krishnaswami**][credit], *ssa-v2*, `notes/concurrent/theorems.md`
(T3) and `notes/concurrent/refinement.md` §§4.13 (R8), 4.15 (rows 6–7),
at `990f4482dfe327f5a27021e26ae4f34469b577f9`.

His [five theorems][author] in `lean/SSA/SC/Conc/EqPoolHolesRuns.lean`
are available under `SSA.V4b3f8f5b`. Silmaril adapted the imports and
names and proved the additional results below on 17 December 2026.

| Evidence | Author’s entry point |
| --- | --- |
| Valid region or pointwise mutual refinement | `Ref.validRegRuns_hasRuns` and `SC.PoolEqAtRuns.equivR` |
| Both validities and pointwise equality, or a semantic pool equation | `SC.PoolEqAtRuns.ctxEqRuns` or `SC.CEqRegRuns.ctxEqRuns`. Supply equivariance, no invention, W1, I0 and locality. |
| A derivation in a general model | `Ref.CDerOn.ctxEqR_order` additionally takes valid specifications and action effects plus checks for enabled law, determinacy, uniformity and total read-only invariance rules. |

**Standard derivations.** Silmaril’s [`semOrder`][api] uses
[standard soundness for the same derivations](standard-semorder.md)
and the [forward inclusion][bridge] into the meaning with inductive
determinacy. The equation clauses are unchanged. Apply Krishnaswami’s
region theorem or the corresponding `labelEq`. This argument does
not validate rules on arbitrary semantic premises.
`not_total_roInv` transfers the [G1 counterexample](total-invariant-on-runs.md)
to the revised premise at names `ℕ`. The derivation theorem does not
rely on that premise or prove general uniformity.

**Institutional evidence.** [`Institution.region_iff` and
`label_iff`][inst] work for any equality on runs. They identify a
native separation contract on a pair of designated terms with
`CEqRegRuns` or `CEqLabRuns`. They retain the final lockset
existential and the name bound on the returned part. In the client
`Native.implemented_iff` maps a Boolean program name to a pair of
regions. At pool equality the resulting sentence suffices for the
same observations, without a derivation. No converse from closed
observations to an open equation is asserted.

## Why arbitrary frames work

[`HoledRuns.mono`][frames] enlarges initial knowledge with the two
indexed posts unchanged. At bind, every extension of the larger set
already qualifies for the continuation. At fork, a fresh name for
the larger set qualifies on the smaller set. At loop, the invariant
grows. Consequently `Fill.CtxEqRuns.outPlus` can test at the union
with the filling and world supports without a machine law. The
separate typing argument `Fill.HasRuns.not_faults` uses the
substitution laws. I0 enters when deriving contextual equality from
the open pool equation.

These results concern SC and the published grammar. The
[earlier independent grammar](run-contexts.md) and all its clients
retain their own sequencing and loop premises.

```sh
m=Silmaril.SSA.StandardClosedRuns.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/StandardClosedRuns.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 StandardClosedRuns
```

The zero counts author topics in the independent library. The
client checks the five author declarations and the versioned predicates.

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[root]: ../../../../Silmaril/SSA/StandardClosedRuns/Thms.lean
[author]: ../../../../Silmaril/SSA/KrishnaswamiClosedRuns/Conc/EqPoolHolesRuns/Thms.lean
[api]: ../../../../Silmaril/SSA/StandardClosedRuns/Equations/Thms.lean
[result]: ../../../../Silmaril/SSA/StandardClosedRuns/Framing/Defs.lean
[frames]: ../../../../Silmaril/SSA/StandardClosedRuns/Framing/Thms.lean
[alloc]: ../../../../Silmaril/Proofs/SSA/StandardClosedRuns/Allocation.lean
[inst]: ../../../../Silmaril/SSA/StandardClosedRuns/Institution/Thms.lean
[bridge]: ../krishnaswami-det-runs.md
[client]: ../../../../tests/ssa/krishnaswami/StandardClosedRuns.lean
[holes]: krishnaswami-closed-contexts.md
