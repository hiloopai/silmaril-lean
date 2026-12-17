# Choosing which value to store at a loop entry

**The forward loop rule holds for any finite binary choice of owned
stores**, with arbitrary valid threaded bodies. Check the round
comparison once for the whole choice. There is no requirement to
match a particular branch with itself across a round.

[Neel Krishnaswami][credit], *ssa-v2*, `notes/concurrent/ghost.md`
at `40205948d21147ae5b2b42aff969102051e0c930`, lines 249–265 and
315–331. In case (c) he asks whether the forward simulation can
dispense with a bound on conversion outcomes. The following
sufficient condition and examples are Silmaril's. They use his
[SC order on runs][orders] without adding any equation rule.

## What to check

Write `;` for stoup substitution. Let `h` convert an input at `M`
to one at `N`. Supply partial validity for the bodies `t` at
`M` and `u` at `N`, and for their common exit `e`. Compare
`h ; u ≤ t ; edge h` at `M`. On the right, convert only a
backedge. Then [`ForwardBackup.forward`][api] gives
`h ; fix e u ≤ fix e t` at `M`.

[The auxiliary condition][defs] uses a valid save `a : M → Z`,
restore `r : Z → M` and pure projection `π : Z → N`.

| At | Check | Meaning |
| --- | --- | --- |
| `M` | `a ; r ≃ id` | An auxiliary entry carries enough information to recover the old entry and part. |
| `M` | `a ; π ≃ h` | Saving and projecting has exactly the observations of the conversion. |
| `Z` | `π ≤ r ; h` | Restoring and converting again can reproduce the projection. Other outcomes are allowed. |

All comparisons are on runs beside every admitted named pool
observer. Equality includes partial validity. The SC assumptions are
equivariance, no invention of names, W1 and locality of base actions.
Neither finiteness nor name retention is a premise of `forward`.

Use `ForwardBackup.of_equations` with [an exact backup][backup].
On the standard heap [`Flush.forwardBackup`][flush] takes just
ownership of the addressed cell and satisfaction of `N` after the
update. Both address and value can depend on the parameter.
At an arrow entry, combine conversions with common endpoints by
`ForwardBackup.choose`. The extra machine assumption is I0 for
base instructions, supplied by `SSA.Designated.SC.Std.not_blocked` on this heap.
`choose_private` and `choose_total` preserve the two hypotheses of
[the silence test][cuts]. `choose_exits` gives the exact union of
their projected exits.

## Why one direction suffices

The [proof][proof] compares the new body with the auxiliary body
`r ; t ; edge a` through the pure map `π`. At `Z`,

```text
π ; u  ≤  r ; h ; u  ≤  r ; t ; edge h  ≃  r ; t ; edge a ; edge π
```

[Krishnaswami's directional uniformity][unif] applies before the
common exit. Prefix the resulting comparison by `a`.
[Rolling the restore around feedback][wrap] cancels `a ; r`.
This proves inclusion of completions, observer reachability, joint
deadlock, autonomous divergence at a specified observer state and
infinitely many marked moves. The pure uniformity proof handles
whole infinite runs. No infinite witness is inferred from
independently matched finite prefixes.

[For a choice][choice], save a tag identifying the selected
branch along with that branch's auxiliary parameter. The restore
uses the tag. Converting again can select the same branch, which
gives the third check. It can also select the other branch.
Consequently the proof supplies no reverse inequality there.

**Limits.** This establishes the many-result forward direction
under the three checks. Silence, totality and absence of thread
formers alone have not been shown to imply them. The general
threaded question remains open. For the opposite direction see
[the single-store name condition][store] and [finite outcomes
with confined bodies][local]. Nondeterminism in the conversion
and nondeterminism in a body are separate.

## Run a conversion with eight outcomes

[`putUpTo n`][range] returns its location and writes any one of
the numbers from zero through `n`. There are exactly `n + 1`
distinct final heaps for each owned input. This family has
arbitrarily large **finite** result sets. Save as `Numbers.lean`.

```lean
module
import Silmaril.SSA.LoopConversion.Thms

namespace SSA.Designated.SC.Std.PrivateStore
open Designated.Ref SSA.Std LoopConversion
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {M : LTyR (thr A).parts [] loc}

example (n : ℕ) (own : HasCell M) :
    CValidLabT numeric (putUpTo n) M ∧ Labels.SilentAt done M (putUpTo n) :=
  ⟨putUpTo_total own n, Labels.silent_of_private equivariantD16 noInventD16 Heap.w1 localActD16
    Store.bridge.i0 (putUpTo_private n) (putUpTo_total own n)⟩

-- All eight values are possible, and the ninth is impossible.
example (i : ℕ) :
    (model ℕ).Mt.Exits (Labels.base (putUpTo 7) () 4) (Heap.single 4 (.num 19))
      ∅ 4 (Heap.single 4 (.num i)) ↔ i ≤ 7 := by
  rw [putUpTo_exits 7 () 4 4 _ _ (by simp)]
  constructor
  · rintro ⟨_, j, hj, eq⟩
    have h := congrArg (fun w : Heap ℕ => w.val 4) eq
    have : i = j := by simpa [single_val_self, Heap.set_val] using h
    rwa [this]
  · exact fun hi => ⟨rfl, i, hi, by simp [Heap.single, set_set]⟩

example : ¬ (model ℕ).Mt.OneOut (Labels.base (putUpTo 7) () 4) (Heap.single 4 (.num 19)) := by
  rw [putUpTo_one_iff 7 () 4 _ (by simp)]
  decide

-- No comparison is required separately for any number i.
example (n : ℕ) (own : HasCell M) {l k} {L : LTyR (thr A).parts [] l} {K : LTyR (thr A).parts [] k}
    {e : Label (A := A) l k} {t u : Label (A := A) (.prod k loc) loc}
    (ve : CValidLab L e K) (vt : CValidLab (.prod K M) t M) (vu : CValidLab (.prod K numeric) u numeric)
    (sq : Labels.Ordered M ((putUpTo n).ssubst u) (t.ssubst (Labels.edge (putUpTo n)))) :
    Labels.Ordered M ((putUpTo n).ssubst (.fix e u)) (.fix e t) :=
  (putUpTo_backup own n).forward ve vt vu sq

end SSA.Designated.SC.Std.PrivateStore
```

## Feedback with fork and join

Append this block to [`Joined.lean`][backup] and save as
`JoinedNumbers.lean`. The old loop forks and joins a fresh child
then jumps back. The new loop first overwrites the cell by
`putUpTo n` and then jumps back forever. Neither returns.
The child transfers no heap cells. The round comparison follows
from the fork/join law, including the old loop's conversion on
feedback. It is proved here for every bound.

```lean
namespace SSA.Designated.SC.Std.PrivateStore
open Designated.Ref SSA.Std LoopConversion
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

example (n : ℕ) : Labels.Ordered (holds (A := A) 0)
    ((putUpTo n).ssubst (.fix (.stoup : Label done done) (.snd .stoup)))
    (.fix .stoup body) := by
  have own : HasCell (holds (A := A) 0) := fun _ _ _ h => Heap.mem_dom_of_eq_some h
  let R := PoolOrders.SC.Std.poolEq A
  have idEq (k) (M : LTyR (thr A).parts [] k) : CEqLab (ξ := Comp.all9BA []) R M .stoup .stoup M :=
    CEqLab.refl equivariantD16 Heap.w1 (SafeRel.ValidLab.stoup (R := scPart (thr A)) scPart_ret M)
  apply (putUpTo_backup own n).forward (idEq _ output).left fork_round.left (back numeric)
  have z := idEq _ (.prod output numeric)
  have w := CEqLab.refl (E := R) equivariantD16 Heap.w1 (putUpTo_total own n).forget
  have c : CEqLab R (.prod output numeric) (Labels.edge (putUpTo n))
      (Labels.edge (putUpTo n)) (.prod output (holds 0)) := by
    refine z.fst.pair ?_
    intro γ x q hq D hx hp
    rw [CTm.den_ssubst_lab]
    exact z.snd.slet w γ x q hq D hx hp
  intro γ x q hq D hx hp
  have ord := (c.slet fork_round.symm γ x q hq D hx hp).2.2.1
  change Pool.LeRet _ _ _ (Tree.bind (Tree.ret (Sum.inr x : Unit ⊕ A)) _) _ _ at ord
  rw [Tree.ret_bind] at ord
  rw [CTm.den_ssubst_lab body]
  exact ord

end SSA.Designated.SC.Std.PrivateStore
```

Run from the repository root.

```sh
m=Silmaril.SSA.LoopConversion.Thms
make check CHECK_TARGETS="+$m"
lake build --wfail +Silmaril.SSA.Refinement.UniformReserve.Fork.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true Numbers.lean
lake env lean -DautoImplicit=false -DwarningAsError=true JoinedNumbers.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 1 LoopConversion
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[orders]: ../krishnaswami-pool-orders.md
[defs]: ../../../../Silmaril/SSA/LoopConversion/Alternatives/Defs.lean
[api]: ../../../../Silmaril/SSA/LoopConversion/Alternatives/Thms.lean
[flush]: ../../../../Silmaril/SSA/LoopConversion/Flush/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/LoopConversion/Backup.lean
[choice]: ../../../../Silmaril/Proofs/SSA/LoopConversion/Alternatives.lean
[unif]: ../../../../Silmaril/SSA/KrishnaswamiPoolContexts/Thread/PoolUnifR/Thms.lean
[range]: ../../../../Silmaril/SSA/LoopConversion/Range/Thms.lean
[backup]: loop-backup.md
[wrap]: loop-factor.md
[cuts]: loop-cuts.md
[store]: loop-flush.md
[local]: loop-conversion.md
