# Refinement on fault-free runs

**Neel Krishnaswami**, *ssa-v2*, revision
`a2ebf544f396e3308a97fe978015623e04822480`,
`notes/concurrent/refinement.md` §§4.1–4.2, 4.5, 4.11 and
`notes/concurrent/invariant-safety.md` §§1.1, 3.1–3.3.
See the [attribution notice][credit] and [comparison of the two notes](refinement-a2ebf544.md).

**Changing the domain adds comparisons. Observing deadlock removes some.**
Together these changes give an order incomparable with either frozen
four-clause order. Thread replacement holds on the new domain under
explicit whole-pool hypotheses. Being below return or bottom still gives
equality there.

The [public API][api] is in `SSA.Refinement.NoFault`. This is a Silmaril
extension of the sequentially consistent (SC) pool. The splitting and
replacement proofs adapt Krishnaswami’s slot, move and divergence arguments
from the [revised port][port] of `PoolBeside.lean` and `PoolReplace.lean`
(under `lean/SSA/SC/Thread/` at the note revision). The new run invariant,
domain laws, rigidity results on arbitrary domains and examples are
independent work. The released orders and transitions are unchanged.

## What the order requires

- `Free M sem E u` excludes a [local fault](localoutcomes.md) in **any**
  live thread at every state reachable from `u`, including `u`. At a
  base action, check all compatible frames and all outcomes fresh for
  the known names. Return and bottom are fault-free. A stop must satisfy
  its token formula.
- `Domain M sem Sp s c p` requires `s` to support `c` and requires
  `Free` at every start used by `ShowsLeS`. Quantify over named
  observers, knowledge extending `s`, observer state, thread id, table
  and token, with `Start`, `StopOk` and `Fits`. This is (R-f) with support.
- `On` compares two members of a chosen set. `Order` chooses `Domain`.
  Both keep ends, coverage, autonomous divergence and infinite marked
  interaction and add a family of [observations](observations.md).
  `LeS` chooses the single `dead` test. It observes the environment
  endpoint when threads remain, none is at bottom and **neither** the
  pool **nor** the environment can transition. `EquivS` is mutual `LeS`.

| Question | Result |
| --- | --- |
| When is a comparison reflexive? | [`refl_iff`, `inclusion_iff`][domains] recover the domain from self-comparisons. At fixed tests and starts, inclusion of orders is equivalent to inclusion of domains. `On.trans` needs no safety law. |
| What changes at fixed observations? | [`of_original_four`, `of_four`, `on_original`, `on_safe`][validity] embed the original and revised safety domains. With the same tests, comparisons agree on the common domain. `Order.weaken` permits fewer tests, more known names and a larger stop post. |
| Is the change strict? | [`Examples.added`, `child_result`][examples] exhibit a supported fork outside both frozen domains. Both branches return. At a named, fitting start a fresh child returns into the outbox. [N6](natural-order.md) gives a standard heap example that also satisfies a full run post. |
| Can a comparison disappear? | `Examples.blocked_original` and `blocked` put a blocked take below return in both frozen orders. The fifth observation forbids this. Return is run-total beside every observer, while the take is stuck even beside the idle one. |

## Replacement and effects

[`split_sim`][split] proves the proposed (O1) split using `Known` and
`Free`. W1 says the support of a resource product is the union of the
two supports. The new base case takes the empty frame in the sibling’s
local check. This supplies the action premise of `BStep.base`. No
continuation has to be safe at a hypothetical part.

For [P3][replace], fix a fitting, known whole pool, a selected entry
at the comparison part, enough names and a compatible token. Assume
W1, persistent actions, no invention and equivariance of the machine
and formula interpretation.

- `replace_four` needs `ShowsLeS`, support of the replacement and
  `Free` of the original pool. Infinite marked runs are included.
- `Order.replace` also asks for `Free` of the **replacement pool**
  beside the same observer and `Factors` on the tests. After merging
  a matched run, splitting back reflects absence of transitions.
  `LeS.replace` supplies factorization for `dead`. Fault freedom of
  the replacement pool is a hypothesis of this proof.

The [rigidity results][rigid] use `Separates`, which holds for the dead
test and the table-sensitive family. `On.below_bot` proves autonomous
divergence is possible from **every** reachable state. `On.bot_rigid`
reverses the comparison without machine laws. Below a supported return,
`On.finish` completes each steps-only prefix with the exact return
configuration, possibly with more known names. `On.return_rigid` uses
support of both trees, W1 and equivariance to replay later moves and
restore exact finite endpoints. Neither reversal requires factorization.

`readOnly_iff` equates the one-way and symmetric readings within the
new order. `roU_of_safe` recovers the frozen `RoU` if the lower tree
is revised-safe. `On.below` proves downward closure for any comparator
class. `avoids_dead_iff` uses observers that can halt to characterize
nonblocking by internal progress at every live, non-bottom endpoint.
`Avoids.nbU` gives the weaker frozen nonblocking predicate.
`On.runTotal` transfers absence of divergence and deadlock for any
chosen observer class when the tests include `dead`. These results
impose no fairness condition.

## Return and stop posts

[`valid_iff`][posts] decomposes [`Outbox.Valid`](outbox.md) exactly into
`Domain`, `Outbox.Returns` and `Stops`. The latter checks the principal
thread at a live stop node and every larger knowledge set. This is a
sufficient way to bound deposits along a run. It avoids reconstructing
a stop event from a final table.

Given validity above, `Order.constant_iff_stops` leaves only the lower
stop bound to prove. For an indexed return post, `Order.valid_iff_stops`
also needs W1 and `Outbox.Independent`. `live_token` shows that an
initially known, still live id has its original token. If every admitted
token formula implies the stop post at later knowledge, `ExactTokens`
suffices for `Order.valid_down`.

Two distinct limits matter. The returning child violates (R-r) even
with the universal post. In `Examples.stop_gap` there are no returns.
The only token formula accepts every part and the post accepts only the
empty part. `stop_run` exhibits an actual detached stop depositing a
nonempty part. This refutes deriving the stop bound from (R-f) and
(R-r) alone. It leaves general stop transfer along an order comparison
open. The indexed-post example below refutes general return transfer
even under five-clause equality.

The split and P3 do not establish all of (O1–O4). In particular these
modules do not migrate the frame, resumption, sequencing or loop
congruences, the equational rules or the typing interface. They give no
rigidity theorem for always-ending deterministic comparators.

## Reproduce

From the repository root, save the next two Lean blocks as `Client.lean`
and `N6Client.lean` outside the library.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.Refinement.NoFault.Examples.Thms +Silmaril.SSA.Refinement.IndexedPosts.Thms +Silmaril.SSA.Refinement.NaturalOrder.Thms'
lake env lean -DwarningAsError=true Client.lean
lake env lean -DwarningAsError=true N6Client.lean
lake env leanchecker --fresh Silmaril.SSA.Refinement.NoFault.Examples.Thms
```

```lean
module

import Silmaril.SSA.Refinement.NoFault.Examples.Thms
import Silmaril.SSA.Refinement.IndexedPosts.Thms

open SSA SSA.Refinement SSA.Refinement.Observations.Examples
open SSA.Machine.DetCounter

example : NoFault.EquivS (mach ℕ) sem (fun _ => ∅) ∅
    NoFault.Examples.twoReturns NoFault.Examples.twoReturns owned :=
  NoFault.equiv_refl_iff.mpr NoFault.Examples.domain

-- On the old domain, with the fifth test, bottom is already rigid.
example (c : Program)
    (h : Observations.Order (mach ℕ) sem {Observations.dead} (fun _ => ∅) ∅ c ⊥ owned) :
    Observations.Order (mach ℕ) sem {Observations.dead} (fun _ => ∅) ∅ ⊥ c owned :=
  NoFault.observations_bot_rigid Observations.dead_laws.2 h

-- Even with five observations, the known-set cardinality is hidden.
example :
    let D : Finset ℕ := {0, 1}
    let r : Program := Tree.ret PUnit.unit
    NoFault.EquivS (mach ℕ) sem (fun _ => ∅) D r temporary owned ∧
      Outbox.Valid (mach ℕ) sem (IndexedPosts.atLeast 3) (fun _ => ∅) D temporary owned ∧
      ¬ Outbox.Valid (mach ℕ) sem (IndexedPosts.atLeast 3) (fun _ => ∅) D r owned := by
  obtain ⟨h, k, _, yes, no⟩ := IndexedPosts.stuck_count
  exact ⟨⟨NoFault.of_observations h, NoFault.of_observations k⟩, yes, fun v => no v.returns⟩

#print axioms NoFault.LeS.replace
#print axioms NoFault.On.bot_rigid
#print axioms NoFault.On.return_rigid
#print axioms NoFault.Order.valid_down
```

For N6, return cannot show a dead state. That suffices for **return below
N6** on the new domain. The reverse direction with five observations
would require excluding dead states of N6 itself.

```lean
module

import Silmaril.SSA.Refinement.NaturalOrder.Thms
import Silmaril.SSA.Refinement.NoFault.Thms

open SSA SSA.Refinement SSA.Refinement.NaturalOrder

variable {A : Type} [DecidableEq A] [Infinite A] (l : A)

example :
    let M := Ref.ModelD16.Mt (Std.modelD16 A)
    let p := Outbox.N5.part l (Val.num 0)
    NoFault.LeS M Std.Fml.sem (fun _ => ∅) {l} (Tree.ret .unit) (N6.program l) p ∧
      ¬ Pool.LeSRev M Std.Fml.sem (fun _ => ∅) {l} (Tree.ret .unit) (N6.program l) p := by
  have hl := Finset.mem_singleton_self l
  refine ⟨?_, (N6.outside _).2⟩
  apply (NoFault.on_iff_of_avoids (NoFault.avoids_ret Observations.dead_laws.2)).mpr
  exact ⟨NoFault.Domain.of_safe (N6.exchange hl).1.safe', NoFault.Domain.of_valid (N6.runs hl),
    (N6.observations hl).2⟩
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[port]: ../../guides/ssa-krishnaswami-revised.md
[api]: ../../../../Silmaril/SSA/Refinement/NoFault/Thms.lean
[domains]: ../../../../Silmaril/SSA/Refinement/NoFault/Domain/Thms.lean
[validity]: ../../../../Silmaril/SSA/Refinement/NoFault/Validity/Thms.lean
[split]: ../../../../Silmaril/SSA/Refinement/NoFault/Split/Thms.lean
[replace]: ../../../../Silmaril/SSA/Refinement/NoFault/Replace/Thms.lean
[rigid]: ../../../../Silmaril/SSA/Refinement/NoFault/Rigidity/Thms.lean
[posts]: ../../../../Silmaril/SSA/Refinement/NoFault/Posts/Thms.lean
[examples]: ../../../../Silmaril/SSA/Refinement/NoFault/Examples/Thms.lean
