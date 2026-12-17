# When the loop forgets a name and leaves a child running

**The loop equation holds if introducing names the conversion may
erase consumes a well-founded rank.** A parent can return a fresh
child ID, detach the child and overwrite heap pointers. Neither round
has to join children. Check the rank on the original program alone.

[**Neel Krishnaswami**][notice] proposes the two simulations in
*ssa-v2*, `notes/concurrent/ghost.md`, lines 237–283 and 315–331
at `40205948d21147ae5b2b42aff969102051e0c930`, case (c).
His standard SC heap, nominal semantics and [order on runs][order]
are used throughout. The proofs here combine Silmaril's independent
[recording argument][record] and [induction on live contacts][contact].
See also the [third-party references][refs].

## Apply the result

Use the [original and converted rounds][record] `t` and `u`, their
common exit `e` and conversion `h`. Supply partial validity of all
four labels, `Labels.Private h`, `Terminates J h`, `Labels.Single J h`
and the two-way round square. Privacy requires local code and stable
model actions. At each admitted input the conversion terminates and
has one pair of result and final heap. The bodies can diverge or have
many outcomes.

Import [`Silmaril.SSA.LoopConversion.SilentTransfer.Descent.Thms`][api].
The namespace is `SSA.LoopConversion.SilentTransfer`.

| Theorem | Additional test | Result |
| --- | --- | --- |
| `simulation_of_rank` | Rank and finite sets as below | Full loop equation |
| `simulation_of_wellFounded` | `NewLoss` is well-founded at each environment and obligation | Full loop equation |
| `simulation_of_unif` | Krishnaswami's pure-map `(poolEqRuns A).Unif` | Full loop equation |
| `chain_of_failure` | The loop equation fails | Pure-map uniformity fails and an infinite chain of new losses exists |

The conclusion compares `fix e t` with `h ; fix e u` at the original
invariant `J`. It includes infinitely many marked observer moves on
one execution. [Divergence in both directions][record] already holds
without a rank or uniqueness.

## Check individual returns

For each original [entry][defs] of parameter and owned part, choose a
rank and a finite set of names to track. `LossRank` asks for four facts.

1. Track every name the conversion can erase from the parameter or
   heap. Names still in the environment, result, final heap or tokens
   count as retained. `LostName.mem` permits tracking the full input.
2. Track only names in the environment or input.
3. Renaming the input while fixing the environment cannot increase
   the rank.
4. At a real right return of one original round, decrease the rank
   strictly or keep it nonincreasing and add no tracked names.

Use `Feedback.mem` for the invariant at such a return.
`Feedback.post` lets ordinary partial thread safety with a stronger
post prove the fourth test. The post can depend on the entry. The
rank can take values in any preorder with well-founded strict order.
For different choices at different environments or obligations,
feed `LossRank.wellFounded` to `simulation_of_wellFounded`.

## Why a counterexample needs infinitely many introductions

Read `NewLoss J t h γ o w x` from `x` to `w`. Start at `x`, follow
original feedbacks and renamings fixing `γ` to `b`, then follow
feedbacks alone to `w`. Some actual conversion exit at `w` erases
a name absent from the parameter and part at `b`. The name is new
relative to this batch. It need not be globally fresh. A single
environment and obligation suffice for the whole chain. Returns can
use different observers. The chain need not be one execution.

The [pure square][square] projects away an inverse program that
remembers what the conversion overwrote. This square needs the
single-outcome premise. Its input type can contain finitely
supported trees, so the conditional reduction uses the pure-map
law on arbitrary nominal types, beyond maps expressed by labels.

On the image of recording, the inverse and final part determine
a [unique original entry][origin]. Restoration recovers it with
tokens unchanged. Composing exact return postconditions on runs
shows that [one auxiliary feedback][back] projects to an actual
original feedback. [Paths and renamings][path] project too. When
a live child makes contact with a private name of the inverse,
that name witnesses an original loss outside the support at the
start of the batch. [Induction on these losses][proof] now supplies
the pure comparison. `LossRank.drops` shows that each such stage
strictly decreases the original rank.

This leaves the unrestricted single-outcome case open when a chain
exists. A chain alone does **not** imply failure. Semantic silence
alone, conversions with several outcomes and arbitrary threaded
receivers, and syntactic derivability remain outside this theorem.

## Run the example

The [client][client] starts with cell 0 pointing to 1. Parent 3
forks child 2, detaches it and returns the address and ID before
the child takes a step. Lean constructs this prefix and proves
`NewLoss` for the new ID. The conversion forgets 2 and overwrites
the pointer to 1. All subsequent original rounds return the
remembered pair unchanged. The rank goes from one to zero.
Lean checks the square and loop equation, and rules out retention,
bounded feedback, joining and locality of the converted round.

For a simpler certificate, take a fixed rank when just the set
of potentially erased names can only shrink. Untracked names can
grow without bound. Save the following as `Example.lean`.

```lean
module
import Silmaril.SSA.LoopConversion.SilentTransfer.Descent.Thms

namespace SSA.LoopConversion.SilentTransfer
open Nom Designated.Ref Designated.SC Designated.SC.Std
open scoped ProdAlg

example {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k m m' : SSA.Std.sigD16.LTy}
    {K : LTyR (thr ℕ).parts Γ k} {J : LTyR (thr ℕ).parts Γ m}
    {t : CTm (thr ℕ) Γ ξ (.prod k m) (.lab m)} {h : CTm (thr ℕ) Γ ξ m' (.lab m)}
    (vt : CValidLab (.prod K J) t J) (γ : (model ℕ).env Γ) (o : Obs)
    (stock : Entry ℕ m → Finset ℕ)
    (cover : ∀ x ∈ postD J γ o, ∀ i, LostName h γ x i → i ∈ stock x)
    (small : ∀ x ∈ postD J γ o, stock x ⊆ supp γ ∪ supp x)
    (step : ∀ x ∈ postD J γ o, ∀ y, Feedback t γ x y → stock y ⊆ stock x) :
    WellFounded (NewLoss J t h γ o) := by
  have cert : LossRank J t h γ o (fun _ => (0 : ℕ)) stock :=
    ⟨cover, small, fun _ _ _ _ => le_rfl, fun x m y b => .inr ⟨le_rfl, step x m y b⟩⟩
  exact cert.wellFounded vt

end SSA.LoopConversion.SilentTransfer
```

From the repository root run

```sh
m=Silmaril.SSA.LoopConversion.SilentTransfer.Descent.Thms
lake build --wfail "+$m" +Silmaril.SSA.LoopConversion.Reset.Thms +Silmaril.SSA.Refinement.UniformReserve.Fork.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/loop-conversion/LossDescent.lean
lake env lean -DautoImplicit=false -DwarningAsError=true Example.lean
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[refs]: ../papers.md
[order]: ../krishnaswami-pool-orders.md
[record]: loop-silent-transfer.md
[contact]: contact-descent.md
[api]: ../../../../Silmaril/SSA/LoopConversion/SilentTransfer/Descent/Thms.lean
[defs]: ../../../../Silmaril/SSA/LoopConversion/SilentTransfer/Descent/Defs.lean
[square]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Descent/Square.lean
[origin]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Descent/Origin.lean
[back]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Descent/Back.lean
[path]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Descent/Path.lean
[proof]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Descent/Lift.lean
[client]: ../../../../tests/ssa/loop-conversion/LossDescent.lean
