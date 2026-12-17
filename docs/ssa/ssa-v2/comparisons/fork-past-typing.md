# Can a fork move past fresh-name generation (S7)?

**Delaying the fork can lose every typing at the same exit.** This
settles the left-to-right `forkPast` test in the [threaded S7 matrix][matrix]
for the original standard heap. The example starts with a **total,
nonblocking** typing. Even a **partial** typing at an arbitrary grade
fails on the right. The [closed clients][clients] use natural numbers
as names and need no hypotheses.

[Neel Krishnaswami][notice] designed the calculus and wrote the
*ssa-v2* notes, rules and source proofs. The witness and theorems here
are Silmaril work on revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
The [release checklist][s7] identifies the question in
`notes/concurrent/theorems.md` §6.1 (S7). The two partial typings
in the equation rule are separate premises. S7 asks when one follows
from the other.

## The two orders

Both programs start on the empty part. The child receives emp, returns
unit and promises emp at level zero. The parent detaches the child's
handle and returns a location and a thread ID. The [exit][defs] requires
the location to be fresh for the incoming environment and the returned
ID. Locations and thread IDs have different syntactic sorts but use
the same nominal atoms in this model.

| Order | What the parent can assume |
| --- | --- |
| `early` — fork, generate, detach, return | The ID is in the environment when the local `new` generates a location. The freshness premise separates their names. |
| `late` — generate, fork, detach, return | The location is already in scope. The parent premise of each fork rule supplies a handle beside the frame. It imposes no freshness test on the ID. |

Here `new` is ghost name generation. It allocates no heap cell.
The [pinned schema][law] requires a local crossed region and a total
typing of it on the frame. `prefix_total` supplies both. `schema`
instantiates `CLaw.forkPast` with the prescribed weakened child and
formulas and swapped binders. The transfer times the frame simplifies
to emp. No typing of `late` is an assumption of the counterexample.

## Why another derivation cannot repair the exit

Use [`late_diagonal`][api] with **any** exit and precondition. At
every environment where that precondition admits the empty part, a
typing of `late` would force the exit to admit the same empty part at
some pair `(x, x)`. The exit `apart` excludes every such pair.

The [proof][proof] follows both region and label derivations. It
tracks subparts of emp through framing and uses the same part at the
exit, so read-only invariance can retain its extra assertion. It also
handles existential witnesses, narrowing and both effect-transfer
rules. The local generator must admit some name at the intermediate
exit. In the fork typing premise the handle with that name fits beside
the subpart. Partial soundness of **detach followed by the jump** and
cancellation of the handle recover the original subpart.

This is a test of the [syntactic parent premise][rules]. It makes no
claim that a running fork reuses a known name. The [semantic fork safety
clause][safe] quantifies over fresh IDs. The [SC scheduling theorem][runs]
assumes validity of both trees.

## Scope and imports

The [public header][api] uses the full `CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)`
with decidable equality and infinitely many atoms. An environment
witness suffices for `late_untypable`. `Examples.total_counterexample`
and `Examples.partial_counterexample` specialize to the empty context.
These results leave reverse `forkPast`, both `forkFork` directions and
total forward `forkJoin` undecided. They assert no equation between the
endpoints.

The later [`dc292323`][rev] and [`418a92e2`][dec] versions keep
the locality and total-on-frame premises. The [`aec6fb55` version][order]
also tracks a computation context. The proof uses only the original
judgment. Matching law premises do not transfer the result to a
different typing table.

```lean
module
import Silmaril.SSA.ForkPastTyping.Examples

open SSA.ForkPastTyping
#check prefix_total
#check late_diagonal
#check Examples.partial_counterexample
#check Examples.total_counterexample
```

Run the old and new clients and the [ownership and axiom audit][audit]
from the repository root.

```sh
old=Silmaril.SSA.ThreadS7.Examples
new=Silmaril.SSA.ForkPastTyping.Examples
make check CHECK_TARGETS="+$old +$new"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/fork-past-typing/Audit.lean
lake env leanchecker --fresh "$new"
lake env leanchecker --fresh "$old"
```

[matrix]: ../../guides/ssa-thread-s7.md#outer-schemas
[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[s7]: ../release.md#s7-and-eliminating-a-typing-premise
[defs]: ../../../../Silmaril/SSA/ForkPastTyping/Defs.lean
[api]: ../../../../Silmaril/SSA/ForkPastTyping/Thms.lean
[clients]: ../../../../Silmaril/SSA/ForkPastTyping/Examples.lean
[proof]: ../../../../Silmaril/Proofs/SSA/ForkPastTyping/Late.lean
[audit]: ../../../../tests/ssa/fork-past-typing/Audit.lean
[law]: ../../../../Silmaril/SSA/Krishnaswami/Conc/EqLaw/Thms.lean
[rules]: ../../../../Silmaril/SSA/Krishnaswami/Conc/Rules/Thms.lean
[safe]: ../../../../Silmaril/SSA/Krishnaswami/Thread/Parts/Defs.lean
[runs]: krishnaswami-fork-scheduling.md
[rev]: ../../../../Silmaril/SSA/KrishnaswamiRevised/Conc/EqLaw/Thms.lean
[dec]: ../../../../Silmaril/SSA/KrishnaswamiDec16/Conc/EqLaw/Thms.lean
[order]: ../../../../Silmaril/SSA/KrishnaswamiRunOrder/Conc/EqLaw/Thms.lean
