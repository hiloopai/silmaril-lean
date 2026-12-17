# May a loop write to a cell and forget its address?

**Yes for [Neel Krishnaswami’s][notice] child program on the
standard SC heap.** It changes an owned zero to one and passes
unit instead of the address. The semantic equation for one round
implies the equation for the loops, including divergence and
infinitely many marked moves. Both bodies and the common exit
may use threads.

Krishnaswami posed the part-changing simulation conjecture in
*ssa-v2*, `notes/concurrent/ghost.md`, lines 237–283 and 315–331 at
`40205948d21147ae5b2b42aff969102051e0c930`. The program is his
[`child1`][child] in `lean/SSA/SC/Std/Example.lean`, lines 54–55 at
`311db28ddf11fee11b2e8cc2f9234134fc68839f`. The loop proofs here
are independent extensions of his [SC order on runs][order].

## What to check

Use [`SSA.Designated.SC.Std.PrivateStore`][api]. The existing
[label `save`][label] wraps the child with a lambda. The initial
label type `input` requires the zero cell and the level-zero
obligation. `output` accepts any part at unit.

Let `t` and `u` be the original and converted bodies, `e` the
common exit. Write `;` for stoup substitution. The one-round
equation compares `t ; edge save` with `save ; u`. An exit passes
through the edge unchanged. A backedge performs the store.

| Declaration | Where it applies |
| --- | --- |
| `save_simulation` | At `input`, the one-round equation gives `fix e t ≃ save ; fix e u`. |
| `save_backup` followed by `.forward` | At any invariant owning the cell, the converted-to-original order on rounds gives that order on loops. |
| `save_backward` | At any invariant owning the cell and retaining the old value’s names, the opposite round order gives the opposite loop order. |
| `save_equation` | The same ownership and retention tests give the equation from the two-way square. |

Supply partial validity of the bodies and the common exit.
No bound on feedback, rank test or equation derivation is needed.
`save_owned`, `save_base` and `save_single` check totality, the
actual write and uniqueness including the final heap. The
[earlier child proof][earlier] supplies privacy and an admitted
input where the owned part changes.

## Why unit suffices

The [proof][store] uses the [store backup][backup]. Temporarily
save the address and the old value, then write one. Restoring this
saved entry reverses the write. Restoring and then performing the
child has the same effect as forgetting the saved pair.

The projection drops the old value first and the address second.
At `input`, the old value is zero and has empty support. The
address still belongs to the domain of the updated heap, hence
to the support of the owned part. Both checks are automatic by
`input_zero`, `input_owned` and `input_retained`. The name
condition in Krishnaswami’s pure uniformity theorem holds on the
auxiliary parameter even though the new parameter has no names.

### Other parameter changes

`SSA.Designated.SC.Std.Flush.projected` applies to
[parameter-dependent writes][flush] followed by any valid pure
label `f`. A conversion equivalent to that sequence also works.
Check that the store establishes its intermediate invariant, that
the old contents’ names survive in the environment, parameter or
updated part, and that `f` keeps the parameter’s names there.
The output label type can differ from the input type.

The [composition proofs][composition] in `SSA.LoopConversion`
also work beyond the standard heap.

- `Projected.project` extends the restore equation through a valid
  label by associativity and sequencing congruence.
- `Projected.names` composes the name tests. Partial validity of
  the pure first map supplies an admitted intermediate state with
  the same heap and tokens, possibly at a different lockset.
- `Labels.ForwardBackup.project` preserves a [forward backup][choices]
  through a valid pure map and a semantic equation. Replaying
  one saved outcome suffices. This proof allows several outcomes
  and requires neither name test.

**Limits.** An overwritten pointer can name something absent
from the updated part. For such an invariant, `save_backup` still
proves the forward direction. A [derived round equation][ranks]
gives equality as well. Equality from a semantic square alone
when such private names disappear remains open here, as does the
general forward conjecture for conversions without a known backup.

## Use the equation

```lean
module

import Silmaril.SSA.LoopConversion.Projected.Thms

namespace SSA.Designated.SC.Std.PrivateStore
open Designated.Ref SSA.Std
open scoped ProdAlg

example {A : Type} [DecidableEq A] [Infinite A]
    {t : Label (A := A) (.prod done loc) loc} {u : Label (A := A) (.prod done done) done}
    (a : CValidLab (.prod output input) t input) (b : CValidLab (.prod output output) u output)
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) output input output t u save) :
    CEqLab (PoolOrders.SC.Std.poolEq A) output (.fix .stoup t) (save.ssubst (.fix .stoup u)) input :=
  save_simulation (SafeRel.ValidLab.stoup (R := scPart (thr A)) scPart_ret output) a b sq

end SSA.Designated.SC.Std.PrivateStore
```

The [regression client][client] proves the square for a loop that
reads the old contents, writes a number, restores and repeats.
Its converted body just repeats. The client excludes a
[separating observer][divergence] for the child, checks the
derived rule with arbitrary old contents and constructs a forward
backup for a choice of stores followed by a jump with unit.

```sh
m=Silmaril.SSA.LoopConversion.Projected.Thms
lake build --wfail "+$m" +Silmaril.SSA.LoopConversion.Range.Thms +Silmaril.SSA.LoopConversion.Ranked.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/loop-conversion/Projected.lean
lake env leanchecker --fresh "$m"
make check CHECK_TARGETS="+$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[child]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Std/Example/Defs.lean
[order]: ../krishnaswami-pool-orders.md
[api]: ../../../../Silmaril/SSA/LoopConversion/Projected/Thms.lean
[label]: ../../../../Silmaril/SSA/LoopConversion/Standard/Defs.lean
[earlier]: ../../../../Silmaril/SSA/LoopConversion/Standard/Thms.lean
[store]: ../../../../Silmaril/Proofs/SSA/LoopConversion/Projected/Store.lean
[backup]: loop-backup.md
[flush]: loop-flush.md
[composition]: ../../../../Silmaril/Proofs/SSA/LoopConversion/Projected/Projection.lean
[choices]: loop-alternatives.md
[ranks]: loop-ranks.md
[client]: ../../../../tests/ssa/loop-conversion/Projected.lean
[divergence]: loop-divergence.md
