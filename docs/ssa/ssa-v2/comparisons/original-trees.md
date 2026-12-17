# S8 · What can an observer distinguish?

**Full λ_lab equality gives identical thread trees before erasure.**
It preserves every open pool observation, even inside a concurrent
context. On the standard heap, one partial typing suffices for a
semantic equation with the original exits. The question about an
unrestricted outer **derivation** remains open.

[Neel Krishnaswami][notice] wrote *ssa-v2*. At revision
`80df7eaef18731316a51ccf036a32b6eb662b033` he asks about multi-step
lifting in `notes/concurrent/theorems.md` §6.1. His
`lean/SSA/Conc/Embed.lean` derives single axiom instances other than
pure uniformity. His later [erased-tree theorem][erased],
`LEqv.den_toE_eq` in `lean/SSA/Conc/EraseSound.lean` at
`bed92cca65c5cd18f093585f182c6932944f0ddc`, uses the extended simple
signature. This new Silmaril proof deals directly with the earlier
`CTm.den`, including the formulas on thread and lock nodes.

## Public API

Import [`Silmaril.SSA.RestrictiveExits.Trees.Thms`][header].
The names below belong to `Silmaril.SSA.RestrictiveExits.Trees`.
Take any signature and original `ThrModel` over infinite names with
decidable equality and a nominal separation algebra.

| Declaration | Guarantee |
| --- | --- |
| `pure_returns`, `fix_unif` | At one environment, a map returning immediately at every entry carries iteration across a commuting square of trees. Both loop bodies and the ordinary exit adapter may use threaded syntax. |
| `den_eq T h γ` | From `h : LEqv u v`, equality of the embedded denotations at every environment. For a label the whole function on incoming entries is equal. |
| `plug_eq`, `plug_pool` | Any original region context preserves the literal equation. For a region result, both directions of `PoolEqAt` hold at every precondition. Neither result requires safety or typing. |
| `semantic_reg_iff`, `semantic_lab_iff` | With machine equivariance and W1, equality in any `EqSem` at fixed refinements is equivalent to partial validity of one side. |
| `heap_reg`, `heap_lab` | For the original `Std.thr`, `specs`, `eff` and `ax`, a single partial typing at any grade supplies that validity. |

The [proof][proof] uses Krishnaswami's `Conc/SameTree` and value
soundness for the elementary equations. For uniformity, choose the
return value of the pure label at each entry. Stoup substitution
translates the square into the hypothesis of `Tree.dagger_unif`
from `Seg/Trees`. Binding both loops to the same exit adapter gives
the desired equation. No intermediate typing or induction on the
number of loop visits is required.

## Why this leaves a proof question

The [client][client] checks the two scheduler layouts at the inhabited
empty heap. Both have the same partial grade. They have identical
trees, even as children of a fork with an immediate join. The existing
[inner separation][inner] still excludes an inner derivation. A test
for nonderivability of the [full outer equation][outer] must therefore
use information beyond the original denotation. Changing just the
observer, frame, or choice of model cannot separate such a pair.

```sh
t=Silmaril.SSA.RestrictiveExits.Trees.Thms
u=Silmaril.SSA.RestrictiveExits.Partial.Thms
lake build --wfail "+$t" "+$u"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/OriginalTrees.lean
lake env leanchecker --fresh "$t"
make check CHECK_TARGETS="+$t +$u"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[erased]: ../../../../Silmaril/SSA/KrishnaswamiCAS/Conc/EraseSound/Defs.lean
[header]: ../../../../Silmaril/SSA/RestrictiveExits/Trees/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/RestrictiveExits/Trees
[client]: ../../../../tests/ssa/OriginalTrees.lean
[inner]: ../../guides/ssa-heap-cycles.md
[outer]: partial-outer.md
