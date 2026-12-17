# Storing the loop parameter on feedback

**On the standard SC heap, each direction of the round comparison
gives the same direction on whole loops** for a store to an owned
cell, with a name check in one direction. In particular, if the
old contents are a number, the proposed change of representation
works for arbitrary partially valid threaded bodies.

[Neel Krishnaswami][notice], *ssa-v2*, `notes/concurrent/ghost.md`
at `40205948d21147ae5b2b42aff969102051e0c930`. Lines 237–265 set
out the two simulations and effect alternatives. Lines 269–283
discuss silence. Lines 311–331 give the store and case (c).
These are Silmaril proofs and examples in his [order on runs][orders].

## Rule for a store

Let `h` write the parameter `x` to the location `l` in the
environment, then jump with `x`. In the deferred loop the owned
cell may still hold an earlier value. In the eager loop it holds
`x` at entry. For equality, the loops must also agree at
exits. For example, the deferred loop can write `x` there.
See [the complete store-deferral example][delay] for the
round equation and both terminating and infinite runs.

More generally, use [`SSA.Designated.SC.Std.Flush.flush l v`][defs].
Both `l` and `v` are pure SSA terms of the computational
environment extended by the current parameter. The store passes
the **whole** parameter on. Both expressions can change value on
feedback. Check the following at every old entry.

- `Updates l v M N` requires ownership of the address and membership
  in the new invariant `N` after the update, with the original
  parameter, thread and lock tokens, and obligations.
- `Retains l v M` requires the names in the overwritten value to
  occur in the environment, parameter or updated part. Numbers
  have no names. See [the pointer test][pointer] when a name is lost.

Give partial validities for the old body `t` at `M`, the new
body `u` at `N` and their common exit `e`. Put
`P = t ; edge h`, `Q = h ; u`, `X = fix e t`, `Y = h ; fix e u`.
Here `;` substitutes a continuation. `edge h` passes exits through
and converts only backedges.

| [Theorem][api] | Round premise at `M` | Needs `Retains`? | Conclusion at `M` |
| --- | --- | --- | --- |
| `Flush.forward` | `Q ≤ P` | No | `Y ≤ X` |
| `Flush.backward` | `P ≤ Q` | Yes | `X ≤ Y` |
| `Flush.simulation` | `P ≃ Q` | Yes | `X ≃ Y` |

[`Labels.Ordered`][ordered] uses `Pool.LeRet` at every admitted
part and name set. Equality is `CEqLab (PoolOrders.SC.Std.poolEq A)`.
All five tests count, including autonomous divergence at an
observer state, infinitely many marks and joint deadlock.
Equality uses the [round equation][square]. The exit test includes
the return value **and the final part**.

## Why the two directions work

`total`, `single` and `private_flush` show that the conversion
terminates with a single nominal outcome, has no thread formers,
and preserves the set of compatible frames. It satisfies
[one-way silence][cuts]. These are semantic guarantees. Neither
body needs a determinacy or nonblocking grade.

For another conversion, [`Labels.backup_forward_of_le` and
`backup_backward_of_le`][rule] require a valid save `a` and restore
`r` with `a ; r ≃ id` and `r ; h ≃ π` for a pure projection `π`.
The store [saves the overwritten value][proof] in an auxiliary
parameter and restores it on demand. Neither program has to
carry that parameter. `retains_iff` identifies the guard exactly
with `π.KeepsNames` at the auxiliary type.

The [directional proof][direction] prefixes the given comparison
by `r`, applies Krishnaswami’s [`LeRet.unif'` or `LeRet.unif`][unif]
to the auxiliary round, and prefixes the result by `a`.
[Rolling feedback][rolling] cancels each save followed by a
restore. The order theorem for the pure projection handles
whole infinite runs. There is no exchange of a witness for
each finite prefix with one witness for all prefixes.

**Scope of case (c).** The source asks for each direction for
every silent, total, single-result conversion without thread
formers. It also asks for the forward direction with arbitrarily
many results. Neither generalization follows here. The auxiliary
equations are additional premises. With both directions of the
square, [isolation by infinitely many marks][pointer] is the exact
residual test on the standard heap. For [confined bodies][delay]
the forward rule allows many conversion results and the reverse
rule works with finite outcomes. For arbitrary threaded bodies, a [choice between stores](loop-alternatives.md)
also satisfies the forward rule. These claims about multiplicity
concern the **conversion**, independently of choices in a body.

## A strict refinement with a closed observer

In [`Flush.Choice`][example], the conversion is the store of `x`
above. The old invariant accepts any number in the cell.
The source body chooses nondeterministically between exit and
feedback, preserving the parameter. The target always feeds back.
Selecting the backedge proves `Q ≤ P`.

[`separation i j`][separation] starts thread 0 with an idle
observer, cell 4 holding `i` and parameter `j`. The original
pool can finish with `j` and the unchanged cell. The converted
pool cannot finish at any endpoint. Thus both the round order and
the loop order are strict. This rules out replacing the two-way
premise by the forward half alone, even for a deterministic
store. The example fails the reverse premise of the conjecture.

Save as `Flush.lean`.

```lean
module
import Silmaril.SSA.LoopConversion.Thms

namespace SSA.Designated.SC.Std.Flush.Choice
open SSA.Std Designated.Ref LoopConversion
open scoped ProdAlg

example : CValidLabT synced writeParam old ∧ Labels.Single old writeParam ∧
    Labels.SilentAt arg old writeParam :=
  ⟨total addr rhs updates, single addr rhs updates,
    Labels.silent_of_private equivariantD16 noInventD16 Heap.w1 localActD16 Store.bridge.i0
      (private_flush addr rhs) (total addr rhs updates)⟩

example : (part 0, Obs.none) ∈ old.at env (.num 7) ∧
    (model ℕ).Mt.Exits (Labels.base writeParam env (.num 7)) (Heap.single 4 (.num 0))
      ∅ (.num 7) (Heap.single 4 (.num 7)) :=
  ⟨admitted 0 7, cell_exit 0 7⟩

-- The rule applies to any two valid rounds and any valid exit at these types.
example {k z} {K : LTyR (thr ℕ).parts Γ k} {L : LTyR (thr ℕ).parts Γ z}
    {e : CTm (thr ℕ) Γ ξ z (.lab k)} {t u : CTm (thr ℕ) Γ ξ (.prod k arg) (.lab arg)}
    (ve : CValidLab L e K) (vt : CValidLab (.prod K old) t old)
    (vu : CValidLab (.prod K synced) u synced)
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq ℕ) K old synced t u writeParam) :
    CEqLab (PoolOrders.SC.Std.poolEq ℕ) L (.fix e t) (writeParam.ssubst (.fix e u)) old :=
  Flush.simulation addr rhs updates ve vt vu retains sq

-- These particular rounds satisfy just the forward premise.
example : Labels.Ordered old (writeParam.ssubst (.fix .stoup back)) (.fix .stoup either) ∧
    ¬ Labels.Ordered old (.fix .stoup either) (writeParam.ssubst (.fix .stoup back)) :=
  ⟨loop_le, not_loop_le⟩

example :
    Pool.Ends (model ℕ).Mt (thr ℕ).sem observer (names 0 7)
      (start (.fix .stoup either) 0 7) .unit (finish 0 7) .unit ∧
    ¬ ∃ σ, Pool.Ends (model ℕ).Mt (thr ℕ).sem observer (names 0 7)
      (start (writeParam.ssubst (.fix .stoup back)) 0 7) .unit σ .unit :=
  separation 0 7

end SSA.Designated.SC.Std.Flush.Choice
```

From the repository root run

```sh
m=Silmaril.SSA.LoopConversion.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true Flush.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 1 LoopConversion
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[orders]: ../krishnaswami-pool-orders.md
[delay]: loop-conversion.md
[defs]: ../../../../Silmaril/SSA/LoopConversion/Flush/Defs.lean
[pointer]: loop-pointer.md
[api]: ../../../../Silmaril/SSA/LoopConversion/Flush/Thms.lean
[ordered]: ../../../../Silmaril/SSA/LoopConversion/Cuts/Defs.lean
[square]: ../../../../Silmaril/SSA/Refinement/UniformDer/Local/Defs.lean
[cuts]: loop-cuts.md
[rule]: ../../../../Silmaril/SSA/LoopConversion/Backup/Obstruction.lean
[proof]: ../../../../Silmaril/Proofs/SSA/LoopConversion/Flush.lean
[direction]: ../../../../Silmaril/Proofs/SSA/LoopConversion/Backup.lean
[unif]: ../../../../Silmaril/SSA/KrishnaswamiPoolContexts/Thread/PoolUnifR/Thms.lean
[rolling]: loop-factor.md
[example]: ../../../../Silmaril/SSA/LoopConversion/Flush/Choice/Defs.lean
[separation]: ../../../../Silmaril/SSA/LoopConversion/Flush/Choice/Thms.lean
