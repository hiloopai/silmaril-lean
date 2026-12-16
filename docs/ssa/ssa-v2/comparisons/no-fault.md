# Refinement on fault-free runs

**Neel Krishnaswami**, *ssa-v2*, revision
`a2ebf544f396e3308a97fe978015623e04822480`,
`notes/concurrent/refinement.md` §§4.1–4.2, 4.5, 4.11 and
`notes/concurrent/invariant-safety.md` §§1.1, 3.1–3.3.
Revision `e62cbca451533ba53a47f62ce5b214cf3ce59a7f` adds the file-by-file
plan in `refinement.md` §4.12. See the [attribution notice][credit],
[earlier comparison](refinement-a2ebf544.md) and
[revised comparison](refinement-e62cbca4.md).

**Changing the domain adds comparisons. Observing deadlock removes some.**
Together these changes give an order incomparable with either frozen
four-clause order. Thread replacement holds on the new domain if the
**upper pool** stays fault-free. Being below return or bottom still gives
equality there.

The [public API][api] is in `SSA.Refinement.NoFault`. This is a Silmaril
extension of the sequentially consistent (SC) pool. The splitting and
replacement proofs adapt Krishnaswami’s slot, move and divergence arguments
from the [revised port][port] of `PoolBeside.lean` and `PoolReplace.lean`
(under `lean/SSA/SC/Thread/` at the note revision). The new run invariant,
domain laws, rigidity results on arbitrary domains and examples are
independent work. The released orders and transitions are unchanged.

The [extension for §4.12][bridge] uses Krishnaswami’s
[local faults and joint stuck observation](../krishnaswami-bridge.md).
Its new proofs of union, downward transfer of fault freedom and congruence
use his split, merge, fork and lock arguments. The headers identify the
adaptations. Import `Silmaril.SSA.Refinement.NoFault.Bridge.Thms` to
use them with the same namespace and order.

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
- [`Order.replace_of_upper`][pull] derives `Free` of the original from
  the upper pool. [`Order.poolLe₂`][pull] replaces two distinct entries
  of a possibly larger pool. Only the **final** pool needs the
  whole-pool hypothesis. Both comparisons still need domain membership
  and compatible tokens.

When every defined action has an outcome, [P7 and P9(a)](typed-endpoints.md)
give equivalence from typed equality or agreement along frames. For
equivalent threads, P3 in reverse first establishes fault freedom of the
replacement pool. The two pools have the same stuck observer endpoints.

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
(R-r) alone. For a [fixed pool state](pool-rules-865fa836.md#what-does-the-union-of-two-pools-guarantee),
the missing test is inclusion of the principal’s reachable stop parts
in the post at each knowledge set. [Across an order comparison](stop-transfer.md),
fixed stop guarantees transfer. Growth of an indexed stop post alone
does not suffice. The indexed-post example below refutes general
return transfer even under five-clause equality.

## What changes at e62cbca4

**O0 and O2 use the same local fault and stuck observation as the port.**
[`free_iff_no_lFault`][faults] uses the [local equivalence](localoutcomes.md)
without any machine law. [`OpenLock.Correspondence.on_iff`][g4] identifies
the five tests on any domain. [G4 and N1](open-lock.md) give the obstructions
to retaining all the old laws.

**O1 sometimes needs more than the order domain.**
`FreeQ M sem Q E u` checks `Pool.LFault` and every outbox entry against
`Q id known` at every reachable state, including the start. Allow every
result at every id to recover `Free`. Use `Pool.only t Post` to forbid
returns by other ids. [`domain_returns_iff`][results] then identifies
the condition at all supported starts with (R-f) and (R-r). The
[run triple](run-validity.md) additionally checks stops. `FreeQ.of_good`
takes the revised `GoodQRev`, monotone posts and the initial outbox
bound. `GoodQRev` only checks the live threads and fit.

| Claim in the revised plan | Result and hypotheses |
| --- | --- |
| (union), `invariant-safety.md` §§1.6, 3.3 | [`FreeQ.union`, `Free.union`][union] require a known, fitting split and W1. Each unit runs with the shared table and the **actual sibling** in `E.beside`. The sibling has an empty table and contributes its slots to the observer part. Union needs no action law or post monotonicity. |
| Restriction to one unit | [`Free.beside`, `FreeQ.beside`][union] merge runs using W1 and persistent actions. The post version takes monotonicity because the merged run may know fewer names. The result concerns this sibling observer. |
| P4 fork | [`Domain.fork`, `LeS.fork`][fork] use the P3 machine laws. Compare the continuations at every allowed split and fresh child id, with the child’s stop formula and the parent’s handle. Supply the two composite domains, or derive them using support, precision and an available split. |
| O3 law proofs | [`poolOrder_of_sreach`][laws] transfers every `Observations.Test` when the upper pool steps to the lower one, under W1, equivariance and known starts. [`poolOrder_of_isim`][laws] and [`poolOrder_of_until`][fork] expose the extra matching obligation on related states. |
| O3 fork-past at `865fa836` | [`Reorder.fork_past`](reorder.md) moves a total local prefix of the parent before the fork, preserving all five observations. Locality alone can lose a child result. |
| Temporary lock | [`EquivS.newlock_destroy`][laws] proves both directions for domain members under W1 and equivariance. [`Domain.newlock_destroy`][laws] constructs the longer side from support, a precise available split and membership of the continuation. |

Two details explain why these proofs work.

1. Splitting a **single transition** under W1 and known names needs only freedom from a current
   fault. For union, `FreeQ.of_cover` follows a valid primary unit
   for each id. For a fresh id it follows the unit of the stepping
   thread. The two projections therefore account for children as well
   as existing results, even if the observer later collects a result.
2. For [`Free.of_covers`][pull], the lower unit excludes its own
   faults. A fault in its sibling would be reproduced at the same
   observer endpoint by the upper unit and survive merging. Under W1,
   local faults are independent of the known set. This argument needs
   only finite coverage and avoids assuming validity of a mixed pool.
   It does **not** infer upper-pool freedom from lower-pool freedom.

These results cover specific parts of O1–O3. They leave the frame,
resumption, sequencing, loop and adequacy migrations, other individual
law proofs, and an O4 typing interface to separate work. They impose
no fairness. The [deterministic pool theorem](deterministic-pools.md)
extends rigidity to terminating base programs, including fresh allocation.

## Reproduce

From the repository root, save the three Lean blocks as `Client.lean`,
`N6Client.lean` and `Units.lean` outside the library.

```sh
make check CHECK_TARGETS="+Silmaril.SSA.Refinement.NoFault.Bridge.Examples.Thms \
  +Silmaril.SSA.Refinement.IndexedPosts.Thms +Silmaril.SSA.Refinement.JointPosts.Thms \
  +Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms \
  +Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms"
lake env lean -DwarningAsError=true Client.lean
lake env lean -DwarningAsError=true N6Client.lean
lake env lean -DwarningAsError=true Units.lean
lake env leanchecker --fresh Silmaril.SSA.Refinement.NoFault.Bridge.Examples.Thms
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

[N6](refinement-e62cbca4.md) now has both directions, including the
absence of joint stuck states on the forked side.

```lean
module

import Silmaril.SSA.Refinement.JointPosts.Thms

open SSA SSA.Refinement SSA.Refinement.NaturalOrder

variable {A : Type} [DecidableEq A] [Infinite A] (l : A)

example :
    let M := Ref.ModelD16.Mt (Std.modelD16 A)
    let p := Outbox.N5.part l (Val.num 0)
    NoFault.EquivS M Std.Fml.sem (fun _ => ∅) {l} (N6.program l) (Tree.ret .unit) p ∧
      ¬ Pool.LeSRev M Std.Fml.sem (fun _ => ∅) {l} (Tree.ret .unit) (N6.program l) p :=
  ⟨JointPosts.n6 (Finset.mem_singleton_self l), (N6.outside _).2⟩
```

In the [token-machine example][units], both branches create and destroy
a lock before returning. Both can be replaced by return despite failure
of revised safety on both sides. At a fitting idle start, child 2
returns instead of stopping. The last example uses Krishnaswami’s
[later live-stop API](../krishnaswami-validity.md) at `6e048a65`.
Its `OkAt` gives both state checks of O1 directly.

```lean
module

import Silmaril.SSA.Refinement.NoFault.Bridge.Examples.Thms
import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms
import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms

open SSA SSA.Refinement SSA.Refinement.Observations.Examples
open SSA.Machine.DetCounter SSA.Refinement.NoFault.Examples

example : Pool.ShowsStuckS (mach ℕ) sem (fun _ => ∅) ∅ twoLocks twoReturns owned :=
  (OpenLock.Correspondence.on_iff.mp twoLocks_equiv.1).2.2.2

example :
    let u := ({0, 1}, Pool.Cfg.one Pool.Tbl.nil 0 twoReturns owned none, PUnit.unit)
    NoFault.Free (mach ℕ) sem idle u ∧
      ¬ NoFault.FreeQ (mach ℕ) sem (Pool.only 0 (fun _ => Set.univ)) idle u :=
  child_gap

example (c : Program) (h : Pool.ValidRuns (mach ℕ) sem (fun _ => Set.univ) (fun _ => ∅) ∅ c owned) :
    NoFault.FreeQ (mach ℕ) sem (Pool.only 0 (fun _ => Set.univ)) idle
      ({0, 1}, Pool.Cfg.one Pool.Tbl.nil 0 c owned none, PUnit.unit) := by
  obtain ⟨start, fit, _⟩ := child_result
  rintro ⟨D, σ, q⟩ run
  have ok := h.runs idle _ _ _ _ _ (Finset.empty_subset _) start (Pool.stopOk_empty _)
    (Pool.fits_one_iff.mp fit) D σ q run
  exact ⟨ok.nofault, ok.out⟩

#print axioms NoFault.FreeQ.union
#print axioms NoFault.Order.poolLe₂
#print axioms NoFault.LeS.fork
#print axioms NoFault.EquivS.newlock_destroy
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
[g4]: ../../../../Silmaril/SSA/Refinement/OpenLock/Correspondence/Thms.lean
[bridge]: ../../../../Silmaril/SSA/Refinement/NoFault/Bridge/Thms.lean
[results]: ../../../../Silmaril/SSA/Refinement/NoFault/Bridge/Results/Thms.lean
[faults]: ../../../../Silmaril/SSA/Refinement/NoFault/Bridge/Faults/Thms.lean
[union]: ../../../../Silmaril/SSA/Refinement/NoFault/Bridge/Union/Thms.lean
[pull]: ../../../../Silmaril/SSA/Refinement/NoFault/Bridge/Pullback/Thms.lean
[fork]: ../../../../Silmaril/SSA/Refinement/NoFault/Bridge/Fork/Thms.lean
[laws]: ../../../../Silmaril/SSA/Refinement/NoFault/Bridge/Laws/Thms.lean
[units]: ../../../../Silmaril/SSA/Refinement/NoFault/Bridge/Examples/Thms.lean
