# Safety, segments and pools in *ssa-v2*

**Neel Krishnaswami** wrote the calculus, notes and pinned Lean proofs.
This comparison uses revision `80df7eaef18731316a51ccf036a32b6eb662b033`
([notice and Lean tree hash][notice]). The source identifiers come from
`notes/concurrent/theorems.md` §6.2 C–E, read with `model.md` §§5.6–5.10
and the corresponding sections of `proofs-safety.md`, `proofs-monad.md`
and `proofs-pools.md` in that directory. Names below are in `SSA`.
[TraceComparison][api] contains the **new Silmaril proofs**.
See the [concurrent index](../concurrent.md) for the other results and
[scholarly sources](../papers.md) for third-party attribution.

## Safety

| Claim | Checked scope and proof |
| --- | --- |
| K1. Ownership composes and cancels | [Tokens][tok] use separate exclusive finite maps for handles and run tokens. [Lock cells][cell] share a formula, add positive rational shares up to one and allow at most one holder. Cancellation lifts from `Cell.cjoin_cancel` through optional entries and pointwise joins to `SepAlg.join_cancel`. [`FMap.supp_eq`][fmap] counts keys and names in values. `FMap.w1`, `prodAlg_W1` and `part_W1` give exact union of supports under a join if the base resource satisfies W1. |
| K1. Obligations | [`Obs.join_iff`, `Obs.Allows`, `Obs.join_set`, `supp_lpart`, `lpart_W1`][obs]. The optional exclusive level and lockset have empty name support. [Process CSL][csl] splits heaps and preserves a shared invariant by `ginv_step` for no-fault and no-race adequacy. That invariant supplies neither fractional lock formulas nor a decreasing wait level. The [native adapters][adapters] retain the SSA resource and obligations. |
| K3a–e. Safety rules | [Erased trees][safe] choose formulas and splits. [Annotated trees][safed] fix the fork and newlock inputs and require precision there. In `Machine`, use `safeT_ret`, `safeTot_ret`, `safeD_ret`, `safeDTot_ret`, then `.bind`, `.frame`, `.conseq` and `.dagger` on the respective predicates. Bind requires known continuation support and safety at each admitted exit with enlarged knowledge. Both return and stop posts are framed, leaving the child unframed. `.mono` on erased and `.weaken` on annotated trees require growth of the posts across name sets. |
| K3d,g. Two fixed points | `SafeT` and `SafeD` use the greatest relation. A supported body may repeat under its invariant. [`SafeTot`][gtotal] and [`SafeDTot`][total] use ordinal stages of the least relation, with a well-founded variant decreasing at each feedback return. `SafeTot.safeT` retains the mode flag. [`ClosedPoolSafety.total_to_partial`][erase] also switches it off. `SafeDTot.safeD` existentially forgets exit and stop locksets. `SafeD.safeT` and `SafeDTot.safeTot` erase annotations. |

## Segments and typed equality

| Claim | Checked scope and proof |
| --- | --- |
| G1–G2. Waiting, order and iteration | [`segPlain`][wait] and [`segN`][nwait] restrict state observations by `ElgotMonad.Fixed` under idempotent waiting on both sides. Their `*_ret_run` rules allow environment moves before return. `*_bind_mono` and `*_dagger_mono` use inclusion in each observation. Both instantiate [`ElgotMonad`][elgot] with its two units, associativity, unfolding, naturality, codiagonal and uniformity. `dagger_dinat` follows. |
| G1–G2. Which functions? | **New** [`Seg.segPlain_adm`, `segPlain_unif`, `NSeg.nsupp_iff`, `segN_adm_iff`][segments]. Plain functions and changes of state are unrestricted. For genuine nominal segments a single finite support must work jointly in input and position. Swapping with a fresh name proves the uniform bounds from the individual segments' bounds. Equivariance of arbitrary sets of outcomes alone gives no such bound. `Seg.ext_mk` binds names fresh for the continuation. |
| G2. Strength | **New** [`ElgotMonad.strength_bind`, `strength_natural`, `strength_assoc`, `strength_snd`, `dagger_strength`, `Hom.app_strength`][strength]. Carrying a parameter through both summands agrees with pairing after iteration, by naturality and uniformity along the pairing map. This is the Kleisli form of [Goncharov, Rauch, Schröder and Jakob](https://arxiv.org/abs/1405.0854v4) §5.1. The interface gives admissible families, without a nominal instance on every computation type. |
| G4. First segments | [`Machine.Bisim`][bisim] is reflexive on finitely supported trees and symmetric. With equivariance, no invention and W1 it is transitive and respects supported bind, iteration and [uniformity][biiter]. [`resCongr`, `toRes_eq_iff`, `toRes_surjective`, `resLift_toRes`][res] construct the quotient. **New** `Machine.factors_toRes_iff` proves unique factorization as equality of morphisms. [`bisim_iff_segFam_cutCls`][cls] tests ends modulo bisimulation at every fitting start. `toRes_thrF_eq_iff` specializes to base trees. |
| G5. Congruence at a type | [`Bisim.tEq`, `TEq.refl`][refl] require safety, known part names, W1, no invention, monotone posts and precise locks in the owned part and in formula parts. `TEq.symm` is unconditional. [Transitivity][teqtrans] also requires machine and formula equivariance. [Frame][teqframe] requires known frame names and precision on the enlarged part. [Bind and actions][teqlaws] and [iteration][teqiter] use equivariance, W1, no invention, support, monotone posts and comparison at the exits or invariant. An action must be fault-free in every frame and preserve that frame at every fresh step. **New** [`TEq.thr_iff`][precision] characterizes matching thread heads by safety, known part names and comparison at every `Gives` continuation in every larger known set. This characterization needs no precision. |

**Corrections.** In [`Seg.Obs.dagger`][obsloop], eventual absence of
moves permits divergence at a label. Returning to the same position
after moving does not suffice. Infinitely many *marked* moves are
a separate observation. For codiagonal, each motionless inner feedback must preserve
the divergence label. See the [two-state counterexample to unrestricted codiagonal][codiag].
The named model has no fault flag. The old frame-sequence account
cannot justify bind with allocation. [G3](../concurrent.md#segments)
uses named environments and a universe bound for reflection.

**False without precision.** In [`ReleaseTest.not_reflexive`][precision]
a totally safe release can hand over a handle and return without one.
Giving up nothing also satisfies the formula but violates the return post.
Typed equality tests both splits. The posts ignore known names and
`sem_locksPrecise` holds. The owned lock alone fails precision.
[Standard formulas][std] satisfy `Std.precise` by induction, including
points-to with unknown value and separating conjunction. Thus both
precision premises hold there. [Revised release][rev] checks precision
in the safety clause itself.

**Limits of G4.** [Bounded finality][final] distinguishes the image of
trees at separating tests from a final system at one environment.
Unrestricted finality and a machine-only waiting bound fail under the
hypotheses of `no_unbounded_final` and `no_uniform_wait_bound`.
The quotient factorization above does not prove the proposed nominal
coproduct. [Pool interpretations][bridge] need safety or additional
machine hypotheses.

## Pools

`Pool.LeS` requires safety on both sides and forward inclusion of
`Ends`, `Covers`, `DivAt` and `Infs` at named, fitting starts with
an admissible stop post. `Le` forbids stop by the entering thread.
`EquivS` and `Equiv` require both directions.

| Claim | Checked scope and proof |
| --- | --- |
| P0. Safe peers | [`FitsAt`][fit] joins all slots, checks token/table agreement and a good table, and separates live from outbox ids. A detached child can retain a run token. Stop consumes it, returning resources to the table or the rest. Return puts a result in the outbox. [`GoodQ.not_fault`, `Good.step`, `Good.move`, `Good.run_not_fault`][good] use fresh steps and fit after moves. Indexed exit posts in `GoodQ.step` must grow. **New** [`Fits.thread_locksPrecise`, `ReleaseTest.not_fits`][pools] explain why the G5 example cannot arise in a fitting pool. |
| P1. Frame | For a continuing step, `Step.frame_of_fits` moves the frame into the thread. `Step.unframe` also uses safety at the smaller part and freshness. [`frame_sim`, `unframe_sim`][frame] handle return and collection. **New** [`FrRel.ends_iff`, `covers_iff`, `divAt_iff`, `infs_iff`][pools] reconstruct the four observations. Add the frame back at the outbox entry unless already collected. `Le.frame` requires a non-stopping thread, a join, W1 and formula equivariance. |
| P2–P3. Composition | [`split_sim`, `merge_sim`][beside] use W1, with persistence for merging. [`PoolTraces.split_run`, `local_runs`, `merge_run`][pairs] use aligned shared tables, parts, known ids, synchronized actions and marks. Splitting needs goodness and W1. Synchronized merging already carries the actual step. [`LeS.replace`][replace] needs only the source pool good and known, matching thread and stop token, W1, persistence, machine and formula equivariance and no invention. It includes all four observations. |
| P8. Congruence | With the P3 machine hypotheses, [`LeS.bind_right`, `LeS.node`][right] compare supported continuations under monotone posts. [`Le.bind_left`][left] compares non-stopping prefixes with both composites safe. [`LeS.fork`][fork] compares child stop and parent with fresh handle separately. [`Le.dagger`][loop] compares safe bodies under a common monotone invariant. [Substitution][holes] and `Fill.ctxLe` give the typed contextual direction. Closed outcome inclusion omits blocking. |
| P8. Inclusion from segments | **New** [`Pool.LeS.of_segFam`][pools] composes `Machine.refNom_of_le` with `LeS.of_cut` at known base-part names and a common universe. Requires both trees safe, W1, equivariance and no invention. First-segment ends here include actual continuations. [`Machine.TRef.leS`][bridge] handles related continuations with persistence. |

**Research.** The open-pool order above does not test deadlock or
waiting levels. [Closed blocking](../../guides/ssa-deadlock-outcomes.md)
does not supply an open congruence with obligations.

## Feedback that drops names

[Scripts of SC pool runs](pool-scripts.md) develop (T1)–(T3) of
Krishnaswami's later Unif proposal in `refinement.md` §4.15. They
cut at any initial thread selection and replay the ambient trace
when replacing the selected run.

**New** [`Pool.RoundPrefix`][api] uses Krishnaswami's [later finite and
mapped comparisons][mapped]. Assume `UnifHyp` and forward inclusion
of the source round with feedback mapped by `τ` in the target round
at every supported invariant entry. No locality or retention of names
is added.

- `unif_of_bot` gives the entire order when the source loop denotes
  bottom at entry. Immediate feedback then stays within the names
  known at the start. `unif_divAt_of_reach_bot` transfers divergence
  at a position reached with **any** bottom thread. The target can
  take infinitely many steps instead.
- `unif_divAt` allows infinite pool-only tails inside finitely many
  rounds. [`before`][prefix] pauses a thread at exhaustion while its
  peers can continue. `silent` shows why genuine bottom from endless
  silent feedback needs the first argument. `unif_infs` transfers
  marked interaction witnessed before exhaustion.
- `dagger_divAt_iff` and `liveBoundary_of_failure` narrow the
  [local divergence question](../corrections.md#pool-uniformity).
  Failure of forward divergence requires a live feedback boundary at **every** depth from
  which the same divergence remains possible, with no reachable
  bottom at that position. Witnesses at different depths need not
  agree. [Autonomous divergence](https://github.com/hiloopai/silmaril-lean/pull/12505)
  compares frames of a fixed pool. The [local label counterexample](../../guides/ssa-local-pool-uniformity.md)
  separates only infinite marked interaction. These results alone
  leave unbounded active feedback unresolved.

## Public client

Build with `lake build --wfail +Silmaril.SSA.TraceComparison.Thms +Silmaril.SSA.Krishnaswami.Std.Thr.Thms`.
Save the following as `Example.lean` and run `lake env lean -DwarningAsError=true Example.lean`.

```lean
import Silmaril.SSA.TraceComparison.Thms
import Silmaril.SSA.Krishnaswami.Std.Thr.Thms

open SSA SSA.Nom
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

example (p : Part 𝔸 (SSA.Heap 𝔸) (Std.Fml 𝔸)) : LocksPrecise Std.Fml.sem p :=
  fun _ c _ => Std.precise c.fml

example {P L X Y : Type} [Nominal 𝔸 P] [Nominal 𝔸 L] [Nominal 𝔸 X] [Nominal 𝔸 Y]
    (E : Seg.NEnv 𝔸 P L) (f : X → (Seg.segN 𝔸 E).T (Y ⊕ X))
    (hf : (Seg.segN 𝔸 E).Adm f) (p : P) (x : X) :
    let M := Seg.segN 𝔸 E
    M.strength p (M.dagger f x) = M.dagger (M.carry f) (p, x) :=
  (Seg.segN 𝔸 E).dagger_strength p hf x

#check ReleaseTest.not_reflexive
#check Pool.LeS.of_segFam
#check Pool.RoundPrefix.unif_divAt_of_reach_bot
#check Pool.RoundPrefix.liveBoundary_of_failure
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/TraceComparison/Thms.lean
[tok]: ../../../../Silmaril/SSA/Krishnaswami/Thread/Tok/Thms.lean
[cell]: ../../../../Silmaril/SSA/Krishnaswami/Thread/Tok/Defs.lean
[fmap]: ../../../../Silmaril/SSA/Krishnaswami/Thread/FMap/Thms.lean
[obs]: ../../../../Silmaril/SSA/Krishnaswami/Thread/Obs/Defs.lean
[csl]: ../../../../Silmaril/Process/Mt/Csl/Thms.lean
[adapters]: ../../guides/ssa-csl-audit.md
[safe]: ../../../../Silmaril/SSA/Krishnaswami/Thread/SafeLaws/Thms.lean
[safed]: ../../../../Silmaril/SSA/Krishnaswami/Thread/SafeDLaws/Thms.lean
[total]: ../../../../Silmaril/SSA/Krishnaswami/Thread/SafeDTotLaws/Thms.lean
[erase]: ../../../../Silmaril/SSA/ClosedPoolSafety/ThreadSafety/Thms.lean
[wait]: ../../../../Silmaril/SSA/Krishnaswami/Seg/Wait/Thms.lean
[nwait]: ../../../../Silmaril/SSA/Krishnaswami/Seg/NamesWait/Thms.lean
[elgot]: ../../../../Silmaril/SSA/Krishnaswami/Seg/Elgot/Defs.lean
[segments]: ../../../../Silmaril/SSA/TraceComparison/Segments/Thms.lean
[strength]: ../../../../Silmaril/SSA/TraceComparison/Strength/Thms.lean
[bisim]: ../../../../Silmaril/SSA/Krishnaswami/Thread/Bisim/Thms.lean
[biiter]: ../../../../Silmaril/SSA/Krishnaswami/Thread/BisimIter/Thms.lean
[res]: ../../../../Silmaril/SSA/Krishnaswami/Seg/Res/Defs.lean
[cls]: ../../../../Silmaril/SSA/Krishnaswami/Seg/Res/Thms.lean
[refl]: ../../../../Silmaril/SSA/Krishnaswami/Thread/TEqRefl/Thms.lean
[teqframe]: ../../../../Silmaril/SSA/Krishnaswami/Thread/TEqFrame/Thms.lean
[teqlaws]: ../../../../Silmaril/SSA/Krishnaswami/Thread/TEqLaws/Thms.lean
[teqiter]: ../../../../Silmaril/SSA/Krishnaswami/Thread/TEqIter/Thms.lean
[precision]: ../../../../Silmaril/SSA/TraceComparison/Precision/Thms.lean
[obsloop]: ../../../../Silmaril/SSA/Krishnaswami/Seg/Base/Defs.lean
[codiag]: ../../../../Silmaril/SSA/Krishnaswami/Seg/BaseCodiag/Thms.lean
[std]: ../../../../Silmaril/SSA/Krishnaswami/Std/Thr/Thms.lean
[rev]: ../../guides/ssa-krishnaswami-revised.md
[final]: ../../guides/ssa-resumption-model.md
[bridge]: ../../guides/ssa-pool-bisim.md
[fit]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolParts/Defs.lean
[good]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolSafe/Thms.lean
[pools]: ../../../../Silmaril/SSA/TraceComparison/Pools/Thms.lean
[frame]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolFrameRun/Thms.lean
[beside]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolBeside/Thms.lean
[pairs]: ../../guides/ssa-pool-traces.md
[replace]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolReplace/Thms.lean
[right]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolCong/Thms.lean
[left]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolSeq/Thms.lean
[fork]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolFork/Thms.lean
[loop]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolLoopCong6/Thms.lean
[holes]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolHoles/Thms.lean
[mapped]: ../../guides/ssa-pool-comparison.md
[prefix]: ../../../../Silmaril/SSA/TraceComparison/Defs.lean
[teqtrans]: ../../../../Silmaril/SSA/Krishnaswami/Thread/TEqTrans/Thms.lean
[gtotal]: ../../../../Silmaril/SSA/Krishnaswami/Thread/Safe/Defs.lean
