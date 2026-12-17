# SC iteration on valid runs

[Neel Krishnaswami][notice], *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 row 2 at
`212a869c4e9041f8e76f2ae708ad5dfabe25f039`, proposes lifting the
returning-thread order through loop feedback using `ValidRuns`.
The [stage 1 theorem][stage1] asks for safety of the two bodies.
The new Silmaril proof (2026-12-17) adapts Krishnaswami’s
[SC loop argument][guarded] to invariants of actual runs.

## Comparing bodies

[**`SSA.Pool.LeRet.dagger_runs`**][api] proves row 2 for arbitrary
threaded bodies. At each supported entry in the common invariant
`J`, compare the two bodies in `LeRet` and show both valid on runs
for `sumPost Set.univ (J D)` at the names `D` known on return.
Then their loops are ordered at every such initial entry.
`EquivRet.dagger_runs` lifts mutual refinement.

Krishnaswami supplied [sequencing on runs][bind] at
`952b94c28e596adacb74fd2256af33d816556940`. At
`19b93989c0e5fa834f9d6f55e99d1fc3b8feda3f`, his
`lean/SSA/SC/Thread/PoolLeRLoopRuns.lean` proves the finite clauses
and `LeRet.dagger_runs_of` with an additional [`ShowsInfS`][inf]
premise. The new theorem has the same arguments through invariant
membership and discharges both infinite clauses. The first client
below constructs exactly that premise.

Krishnaswami’s later §4.15 at
`4b7f6b5085ac930ff26a10957c82338f8e0799eb` proposes putting the
more general `LoopHyp` on runs. The independent proof here works
directly at a common feedback value. It leaves comparisons between
different state representations to separate rules.

In the [body proof][body], `Iter.BodyLe.rounds` changes the first
round by `LeRet.bind_left` and the tail by `LeR.bind_right_runs`.
Taking equal counts in the rule below proves the loop comparison.

**The invariant need not grow.** `LeRet.dagger_of_body_runs` omits
`hJ`. At `D`, admit an entry witnessed in `J K` for some
`sd ⊆ K ⊆ D` already supporting the feedback value. This enlarged
invariant grows. The body comparison extends from `K` by monotonicity
of the order. Every actual feedback qualifies at the name set of
its own outbox. The [proof][body] uses W1 to track those names.

## Comparing rounds

[`SSA.Pool.LeRet.dagger_of_rounds_runs`][api] proves the full
[five-clause order][order] on the loops. At **each** supported entry
`(a, p) ∈ J D`, for every lower bound `ℓ`, find source and target
counts `n, m ≥ ℓ` such that `Tree.rounds c n a ≤ Tree.rounds d m a`
at `p`. The counts may depend on `D, a, p, ℓ`. The comparison is
itself in `LeRet`, including infinite behavior within a round.

The [other premises][defs] are W1, `PersAct` for each action, machine
equivariance and `NoInvent`, equivariant formula semantics, a growing
invariant `J`, and common finite support `sd ⊆ D` for the two body
functions. For either body, a left return exits and a right return
re-establishes `J` at the names then known. The principal has empty
stop postcondition. Children can stop. The rule needs neither a bound
on running time nor fairness, determinacy, purity or termination.
Both sides use the same feedback type and entry.

## Why the infinite clauses hold

| Observation | Proof |
| --- | --- |
| Complete exits, observer reachability, joint deadlock | [Cutoffs][cut] preserve any finite witness for all sufficiently large counts. For deadlock, expose the head of every live thread. [Bind][rounds] each prefix to the target loop. |
| Infinitely many marked moves | [Delay feedback][marked] until a marked move has occurred. Each restart in the coinduction costs at least one mark. |
| Silent divergence at a specified observer state | [Halt][silent] at its orbit under permutations fixing the initial names. At bottom the proof is immediate. Otherwise a large enough target count forces a real pool step before the next restart. Rename back to the specified state. |

The [boundary proof][boundary] compares the rounds beside the same
observer. Keep [both readings][gate] of the run up to its first
feedback. Validity beside the source observer identifies the returned
state and part and still applies after the observer consumes them.
Known names prevent reuse of the principal’s id, and validity prevents
surviving children from returning another result. The target observer
can then read the remaining run. No inference of tree safety is needed.

## Public client

Save this as `Iteration.lean`.

```lean
module
import Silmaril.SSA.RunCong.Iter.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeFin.Thms

open SSA SSA.Pool SSA.Nom SSA.SepAlg
open scoped Pointwise ProdAlg

variable {N W F A Y : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  [Nominal N F] [Nominal N A] [Nominal N Y] {S : ActSig}
  [∀ k, Nominal N (S.Arg k)] [∀ k, Nominal N (S.Ret k)]
  {M : Machine N S W} {sem : F → Set (Part N W F)} {sd D : Finset N}
  {c d : A → Tree (thrSigF N F S).R (Y ⊕ A)}
  {J : Finset N → Set (A × Part N W F)} {a : A} {p : Part N W F}

variable (w : NomSepAlg.W1 N W) (m : ∀ x, M.PersAct x)
  (e : M.Equivariant) (i : M.NoInvent)
  (s : ∀ (π : FinPerm N) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
  (j : ∀ D D', D ⊆ D' → J D ⊆ J D')
  (l : FunSupports (↑sd : Set N) c) (r : FunSupports (↑sd : Set N) d)
  (vl : Iter.BodyValid M sem J sd c) (vr : Iter.BodyValid M sem J sd d)
  (hs : sd ⊆ D) (ha : Supports (↑D : Set N) (Tree.ret a : Tree (thrSigF N F S).R A))
  (hp : (a, p) ∈ J D)

include w m e i s j l r vl vr hs ha hp

example (h : Iter.BodyLe M sem J sd c d) :
    ShowsInfS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger d a) p := by
  have f := LeRet.dagger_runs w m e i s j l r vl vr h hs ha hp
  exact ⟨f.shows.divAt, f.shows.infs⟩

omit j in
example (h : Iter.BodyLe M sem J sd c d) :
    LeRet M sem D (Tree.dagger c a) (Tree.dagger d a) p :=
  LeRet.dagger_of_body_runs w m e i s l r vl vr h hs ha hp

example (blocks : ∀ n, Iter.BodyLe M sem J sd (Tree.rounds c (2 * n))
    (Tree.rounds d (3 * n))) : LeRet M sem D (Tree.dagger c a) (Tree.dagger d a) p := by
  refine LeRet.dagger_of_rounds_runs ⟨w, m, e, i, s, j, l, r, vl, vr, ?_⟩ hs ha hp
  intro D' a' p' hD' ha' hp' k
  exact ⟨2 * k, 3 * k, by omega, by omega, blocks k D' a' p' hD' ha' hp'⟩

#print axioms SSA.Pool.LeRet.dagger_of_rounds_runs
#print axioms SSA.Pool.LeRet.dagger_runs
#print axioms SSA.Pool.EquivRet.dagger_runs
#print axioms SSA.Pool.LeRet.dagger_of_body_runs
```

```sh
lake build --wfail +Silmaril.SSA.RunCong.Iter.Thms +Silmaril.SSA.Krishnaswami.Thread.PoolBridgeFin.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true Iteration.lean
lake env leanchecker --fresh Silmaril.SSA.RunCong.Iter.Thms
```

## Fork and join with an exact heap invariant

In this variation on [Krishnaswami’s N5 example][n5], each round
lends the cell at address 0 to a child that stops, joins the child,
and feeds back `()`. The join specification allows any value
in the cell. On actual runs the child leaves the original value 0.
The other body simply feeds back `()`.

The client proves the loops equivalent and refutes the stage 1
triple **for this invariant**. That triple must also account for a
hypothetical deposit of 1. The client uses safety with *unrestricted*
results for the existing fork–join law on one body. Its invariant
proof uses `fjRet_validRuns`. The example makes no assertion about
whether a different invariant could give a stage 1 proof.

<details>
<summary>Standard heap client and reproduction commands</summary>

Save this as `ForkJoin.lean`.

```lean
module
import Silmaril.SSA.RunCong.Iter.Thms
import Silmaril.SSA.KrishnaswamiRuns.Std.ValidNotSafe.Thms
import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawForkJoinR.Thms

open SSA SSA.Nom SSA.SepAlg SSA.Pool SSA.Ref SSA.Std
open scoped Pointwise ProdAlg
noncomputable section

private abbrev M := (modelD16 ℕ).Mt
private abbrev sem := (thrD16 ℕ).sem
private abbrev R := (thrSigF ℕ (Fml ℕ) (modelD16 ℕ).sig).R
private abbrev part := Part ℕ (Heap ℕ) (Fml ℕ)
private abbrev cell (n : ℕ) : part := statePart (Heap.single 0 (Val.num n))
private abbrev J (_ : Finset ℕ) : Set (Unit × part) := {e | e.2 = cell 0}
private abbrev d (_ : Unit) : Tree R (Unit ⊕ Unit) := Tree.ret (.inr ())
private abbrev c (_ : Unit) : Tree R (Unit ⊕ Unit) :=
  fjThen (Fml.ptAnyF 0) (fun v => nomatch v) (d ())

theorem fails_stage_one : ¬ M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) {0} (c ()) (cell 0) := by
  refine fjThen_not_safeD (p₁ := cell 1)
    (Body.mem_sem_ptAny.2 ⟨_, rfl⟩) (Body.mem_sem_ptAny.2 ⟨_, rfl⟩) ?_
  intro D h
  have he : cell 1 = cell 0 := h.unfold.ret (.inr ()) rfl
  have hf := congrArg (fun p : part => p.1.val 0) he
  change (Heap.single 0 (Val.num 1)).val 0 = (Heap.single 0 (Val.num 0)).val 0 at hf
  rw [single_val_self, single_val_self] at hf
  cases hf

theorem loops_equivalent : EquivRet M sem {0} (Tree.dagger c ()) (Tree.dagger d ()) (cell 0) := by
  have he : M.Equivariant := ModelD16.mt_equivariant equivariantD16
  have hp : cell 0 ∈ sem (Fml.ptAnyF 0) := Body.mem_sem_ptAny.2 ⟨_, rfl⟩
  have hs : ∀ D : Finset ℕ, Supports (↑D : Set ℕ) (d ()) :=
    fun D => Machine.supports_ret_inr.2 (fun π _ => Tree.smul_ret π _)
  have hc : Supports (↑({0} : Finset ℕ) : Set ℕ) (c ()) :=
    supports_fjThen (supports_ptAnyF (by simp)) (hs {0})
  have vl : Iter.BodyValid M sem J {0} c := by
    rintro D _ p hD _ rfl
    have hv := fjRet_validRuns Heap.w1 he (thrD16 ℕ).sem_smul (thr_preciseD16 _) hp
      (hc.mono (Finset.coe_subset.2 hD)) (hs D)
    refine hv.conseq ?_ (fun _ => subset_rfl)
    rintro D' ⟨_ | _, q⟩ hq
    · exact trivial
    · exact hq
  have vr : Iter.BodyValid M sem J {0} d :=
    fun D _ _ _ _ h => ValidRuns.ret (hs D) (fun _ _ => h)
  have eq : ∀ D : Finset ℕ, {0} ⊆ D → EquivRet M sem D (c ()) (d ()) (cell 0) := by
    intro D hD
    have v : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (c ()) (cell 0) :=
      fjThen_safeD (thr_preciseD16 _) hp (hc.mono (Finset.coe_subset.2 hD))
        (fun D' _ _ _ => Machine.safeD_retRev (hs D') trivial)
    have h := EquivR.fork_join Heap.w1 he (thrD16 ℕ).sem_smul (Tree.childStops_ret ()) v
      (by rw [Tree.ret_bind]; exact Machine.safeD_retRev (hs D) trivial)
    rwa [Tree.ret_bind] at h
  exact EquivRet.dagger_runs Heap.w1 (ModelD16.mt_persAct localActD16 Heap.w1) he
    (ModelD16.mt_noInvent noInventD16 Heap.w1) (thrD16 ℕ).sem_smul (fun _ _ _ => subset_rfl)
    (fun π h _ => hc π h) (fun π h _ => hs {0} π h) vl vr
    (by rintro D _ _ hD _ rfl; exact eq D hD)
    (Finset.Subset.refl _) (fun π _ => Tree.smul_ret π _) rfl

end
#print axioms fails_stage_one
#print axioms loops_equivalent
```

```sh
lake build --wfail +Silmaril.SSA.RunCong.Iter.Thms +Silmaril.SSA.KrishnaswamiRuns.Std.ValidNotSafe.Thms +Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawForkJoinR.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true ForkJoin.lean
```

</details>

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[stage1]: ../../../../Silmaril/SSA/KrishnaswamiErasure/Thread/PoolLeRLoop/Thms.lean
[guarded]: ../krishnaswami-guarded.md
[order]: ../../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeR/Defs.lean
[api]: ../../../../Silmaril/SSA/RunCong/Iter/Thms.lean
[defs]: ../../../../Silmaril/SSA/RunCong/Iter/Defs.lean
[cut]: ../../../../Silmaril/Proofs/SSA/RunCong/Iter/Cut.lean
[rounds]: ../../../../Silmaril/Proofs/SSA/RunCong/Iter/Rounds.lean
[marked]: ../../../../Silmaril/Proofs/SSA/RunCong/Iter/Marked.lean
[silent]: ../../../../Silmaril/Proofs/SSA/RunCong/Iter/Silent.lean
[boundary]: ../../../../Silmaril/Proofs/SSA/RunCong/Iter/Boundary.lean
[gate]: ../../../../Silmaril/Proofs/SSA/RunCong/Iter/Gate.lean
[bind]: run-cong-bind.md
[inf]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolBridgeFin/Defs.lean
[body]: ../../../../Silmaril/Proofs/SSA/RunCong/Iter/Body.lean
[n5]: ../../../../Silmaril/SSA/KrishnaswamiRuns/Std/ValidNotSafe/Thms.lean
