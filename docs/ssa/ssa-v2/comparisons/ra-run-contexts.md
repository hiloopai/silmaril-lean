# RA adequacy in Krishnaswami’s run-typed contexts

**A pair of fillings has Neel Krishnaswami's SC contextual order exactly
when it has the same order on the non-atomic release–acquire machine.**
This also holds for contextual equality. Test the original SC programs
on RA with any compatible history, using a view current on the owned
part alone. Both starts exclude reachable faults. The comparison
retains possible deadlock, divergence and nominal exits with erased
memory.

[**Neel Krishnaswami**][credit], *ssa-v2* at
`990f4482dfe327f5a27021e26ae4f34469b577f9`,
`notes/concurrent/refinement.md` §§4.7 and 4.15, rows 6–7.
His [SC theorems](krishnaswami-closed-contexts.md) in
`lean/SSA/SC/Thread/PoolHolesRuns.lean` and `PoolAdequacyR.lean` use
`SSA.V4b3f8f5b.SC.Pool.HoledRuns`. The [comparison][defs] and
[grammar translations][proof] here are independent Silmaril proofs.

## Choose the comparison

[Import][api] `Silmaril.SSA.RARunContexts.Thms`. The names below are
in `SSA.RARunContexts`.

| Given | Use | Additional conditions |
| --- | --- | --- |
| A filling with the declared types on runs and a closing program | `holed` excludes RA faults and identifies its erased out⁺ with the SC answer. | Equivariant satisfaction, empty initial tokens, empty principal stop post and `CurAt`. |
| Krishnaswami’s `Fill.CtxLeRuns` or `Fill.CtxEqRuns` | `ctxLe_iff`, `ctxEq_iff` preserve and reflect the relation. `Compare.test` evaluates it in a program. | Equivariant satisfaction. No growth condition on the hole or bind posts. |
| Pointwise SC order and both filling types | `ctxLe` gives RA contextual order. `eq_iff_both` identifies equality with mutual inclusion. | I0 for pointwise order to imply inclusion. Equality with mutual inclusion needs no I0. |
| Standard region or label equation | `regionEq`, `labelEq` give RA contextual equality. | Either flag and all rules of the standard calculus. |

[Closed adequacy](closed-over-plus.md) applies after the author's
substitution theorem. To use his SC tests, [`HoledRuns.mono`][mono]
adds the filling support and the names of the owned and framed worlds to the program's
known set. The tree and both posts stay fixed. Conversely, lifting
a whole framed SC heap gives an admissible RA start. Neither
direction requires I0, the exclusion of empty success sets for
base actions.

## When the grammars agree

The earlier [RA comparison](ra-standard-order.md) uses
`SSA.Pool.HoledRuns`. Its bind requires a growing intermediate
return post and a growing stop post. Krishnaswami's bind requires
neither. His loop requires a growing exit post. Both loop rules
require a growing invariant.

* [`toAuthor`][grammar] keeps the stop post and permits any growing upper bound
  on the return post. For closing tests, all returns suffice.
  Thus `CtxLe.independent` holds without assumptions about growth.
* Given W1 and growing **hole** posts, `stable` translates a program
  from the author's grammar. It uses the greatest growing subpost
  of each intermediate return post. Membership at a known set
  requires membership at all its supersets. Valid runs of fixed
  trees already meet this test. At a hole, its post grows.
* `toIndependent` keeps both final posts unchanged if the stop post
  grows. `grammar_iff` gives equivalence when the final return post
  also grows. These are sufficient conditions.
* At closing tests the principal stop post is empty.
  `le_iff_independent` and `eq_iff_independent` therefore require
  growth only at the holes. Region and label posts are constant in
  the known set. Arbitrary hole posts still admit the direct
  SC–RA comparison above.

## A program using unrestricted bind

The [client][client] runs Krishnaswami's N6 fork/join, then passes
the returned zero cell to the G1 fork/join or its serial equivalent.
The intermediate post permits arbitrary parts when the address is
unknown. Adding that address excludes the cell containing one.
The client proves this post is nonmonotone, types the bind in
Krishnaswami's grammar, and retypes the same program in the earlier
grammar. On every compatible current input the only erased RA
outcome is unit with the **entire initial heap unchanged**.

The result concerns the annotated SC programs and the non-atomic
`Over` machine. It gives no equality of raw histories or atomic
programs and no converse from contextual tests to open pool order.

```lean
module
import Silmaril.SSA.RARunContexts.Thms

open SSA SSA.Designated.Ref SSA.RunEffects.TotalInvariant

example : RARunContexts.CtxEq (RAV.overT ℕ) T.sem (regTy post pre) ∅
    (regFill parallel) (regFill serial) :=
  RARunContexts.regionEq (RAV.overT ℕ) equation
```

```sh
m=Silmaril.SSA.RARunContexts.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.RunCong.Closed.Examples.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/ra-run-contexts/Client.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 RARunContexts
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/RARunContexts/Thms.lean
[defs]: ../../../../Silmaril/SSA/RARunContexts/Defs.lean
[grammar]: ../../../../Silmaril/SSA/RARunContexts/Grammar/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/RARunContexts/Grammar.lean
[client]: ../../../../tests/ssa/ra-run-contexts/Client.lean
[mono]: ../../../../Silmaril/SSA/StandardClosedRuns/Framing/Thms.lean
