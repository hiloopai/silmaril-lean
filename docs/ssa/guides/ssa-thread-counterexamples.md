# Shared locks and comparable thread IDs in Neel Krishnaswami’s concurrent SSA

**Neel Krishnaswami** identifies two invalid equations in *ssa-v2*,
`notes/concurrent/equations.md` §4.13, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [attribution and permission notice](../../NOTICES/KrishnaswamiSSA/README.md).
The closed witnesses, calculations of all outcomes and proofs of
nonderivability here are new. The pinned calculus and scheduler are unchanged.

Both equations fail under the **original scheduler observation**, even though
it erases blocked runs. We type both sides at a common precondition, exit
contract and effect. We then close them inside the same typed context.
Here is the entire outcome set in each case, for any initial heap `w`.

| Closed region | Pool outcome | Scheduler `out` |
|---|---|---|
| `shared true` | Deadlock only | `some ∅` |
| `shared false` | Return unit | `some {some (ν∅. ((), w))}` |
| `ids true` | Return distinct IDs | `some {some (ν{b,a}. ((a,b), w))}` with `a ≠ b` |
| `ids false` | Return the same ID twice | `some {some (ν{b}. ((b,b), w))}` |

Here `νB. x` denotes `Nom.Res.mk B x`. The displayed names are fresh for
`w`. An outer `none` would indicate a possible fault. An inner `none`
would indicate possible divergence. Neither occurs. The empty set in the
first row contains no exit. Merely exhibiting one blocked schedule would
leave open the possibility of a successful schedule.

## Shared acquire–release

The hole is the child of a fork. Main creates a level-zero lock with empty
invariant, splits ownership in half and takes the lock with one share. It
keeps the held token and lends the other share to the level-one child.

```text
main                         child
newlock ℓ
acquire ℓ
fork child                   acquire ℓ; release ℓ   [only if take]
join child                   return ()
release ℓ
destroy ℓ
return ()
```

With the acquisition, the child waits for main to release the lock and main
waits for the child to end. With the pair erased, the child ends, the join
returns the lent share, and main releases the lock. The two shares then
permit destruction. This realizes Krishnaswami’s proposed holding thread
with a finite circular wait. The context can finish on the right.

The child is typable even in total mode because its lock is below its
thread level. The context uses a **partial** join while the lock is held.
At the closed contract, `shared_not_total` excludes every total typing of
`shared true` in the standard calculus. This example concerns a share of
one half. It leaves the whole-lock rule of §4.12 intact.

## The relay equation

The proposed law replaces a fresh thread `a` whose only job is to join
`b` with `b` itself. In the closing context `b` is a fresh child that
returns immediately. The continuation is `r(x) = join x; return (x,b)`.
Direct join consumes the original handle. The alternative transfers that
handle to the relay and joins the relay. Each handle is consumed once.
The levels of the original child, relay and main are respectively 0, 1
and ⊤. Both closed programs type in total mode.

Even though `b` has stopped, it is still registered when the relay is
forked. Thus `b` belongs to the pool’s support, and the fresh `a` must
differ from it. The standard signature has a thread-ID type and products
but no instruction for comparing IDs. The observation compares the
components of the returned pair. A common permutation preserves their
equality. Conversely, two such private pairs fresh for the same heap
represent the same result exactly when they have the same equality pattern.
No particular spelling of a private name is observable.

Krishnaswami relates this to decision 16 of `notes/lab-assertions-fork.md`
§9 and equation (17) of Kammar, Liell-Cock, Lindley, Matache and Staton,
[*An Equational Axiomatization of Dynamic Threads via Algebraic Effects*](https://arxiv.org/abs/2602.05850v1).
The counterexample uses SSA’s observable names. It makes no claim against
the law in a language where identifiers serve only to wait.

## Public API and proof dependencies

Import [`Silmaril.SSA.ThreadCounterexamples.Thms`](../../Silmaril/SSA/ThreadCounterexamples/Thms.lean).
The [programs and contracts](../../Silmaril/SSA/ThreadCounterexamples/Defs.lean)
and results are in `SSA.ThreadCounterexamples`.

| Results | Interpretation |
|---|---|
| `borrower_der`, `relay_der`, `sharedCtx_der`, `idsCtx_der`, `shared_der`, `ids_der` | Derivations for the fragments, one-hole contexts and plugged programs. They use `CRule.NoEqEffect` with arbitrary equation axioms. The common region effect `Fx.none` asserts no effect predicates. |
| `shared_pool`, `ids_pool` | Exact four-tag outcomes on `ClosedPoolSafety.closedPool` for any equivariant, non-inventing machine on the standard action signature and heap. |
| `shared_output`, `ids_output`, `ids_observation`, `shared_counterexample`, `ids_counterexample` | Exact results and inequalities for the full model `M` at every heap. The observation and inequality theorems require no supplied fresh names. |
| `sameID_mk`, `private_pair_eq` | Comparison on nominal results and classification of pairs bound at both components. |
| `borrower_not_poolEqAt`, `relay_not_poolEqAt` | Failure of open pool equality at `borrowerPre` and `relayPre`. |
| `borrower_not_derivable`, `relay_not_derivable` | No `CDer` equation under `Std.specs`, `Std.eff` and `Std.ax`, at either flag and any exit contract of the stated shape. |

The name type is infinite with decidable equality. The derivations adapt
Krishnaswami’s `lean/SSA/Std/ExampleLock.lean` and `Std/Assn.lean`.
The calculations unfold `CTm.den`, erase the annotations with
`Tree.forget` and use the actual turns in `Thread/Pool.lean`.
At most one thread is enabled at each step. The proofs quantify over all
fresh choices and use [pool progress and scheduler adequacy](ssa-deadlock-outcomes.md)
to establish existence and recover `out`. No fairness assumption is needed.

For open equality, the same calculations apply to the typing machine
`Mt`. Krishnaswami’s `CCtxDer.out_eq_of_poolEqAt` in
`lean/SSA/Conc/CtxSound.lean` would force equal scheduler outputs at
the empty heap and frame. The initial token `obs(⊤, ∅)` satisfies
`root` there. [`OuterSoundness.region`](compilers/ssa-outer-soundness.md)
would give open equality from a derivation with either flag, even with
effect transfer. This yields the two contradictions.

## Reproduce

Save the Lean block as `/tmp/ThreadClient.lean`. From the checkout root run

```sh
lake --wfail build +Silmaril.SSA.ThreadCounterexamples.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true /tmp/ThreadClient.lean
```

```lean
module

public import Silmaril.SSA.ThreadCounterexamples.Thms

open SSA SSA.Nom SSA.Ref SSA.Std SSA.ThreadCounterexamples
open scoped SSA.ProdAlg

example (w : Heap ℕ) : output (shared true) w = some ∅ :=
  shared_output true w

example (w : Heap ℕ) : output (shared false) w = some {some (Res.mk ∅ (PUnit.unit, w))} :=
  shared_output false w

example (take : Bool) :
    CDerOn (specs ℕ) (eff ℕ) (ax ℕ) CRule.NoEqEffect
      (.reg .part (returns ℕ .unit) (shared take) (root ℕ []) Fx.none) :=
  shared_der take

example (proxy : Bool) :
    CDerOn (specs ℕ) (eff ℕ) (ax ℕ) CRule.NoEqEffect
      (.reg .tot (returns ℕ idsTy) (ids proxy) (root ℕ []) Fx.none) :=
  ids_der proxy .tot

example (w : Heap ℕ) (proxy : Bool) :
    ∃ r, output (ids proxy) w = some {some r} ∧ (SameID r ↔ proxy = false) :=
  ids_observation proxy w

example (flag : Bool) :
    ¬ CDer (specs ℕ) (eff ℕ) (ax ℕ)
      (.eqReg flag (borrowerType ℕ) (borrower true) (borrower false) (borrowerPre ℕ)) :=
  borrower_not_derivable flag (borrowerType ℕ)

example (flag : Bool) :
    ¬ CDer (specs ℕ) (eff ℕ) (ax ℕ)
      (.eqReg flag (returns ℕ idsTy).wk (relay true) (relay false) (relayPre ℕ)) :=
  relay_not_derivable flag (returns ℕ idsTy).wk
```

For a transitive axiom check, append `#print axioms` with a fully qualified
name such as `SSA.ThreadCounterexamples.relay_not_derivable`. The repository
checker can replay the compiled modules individually.

```sh
for f in Silmaril/SSA/ThreadCounterexamples/*.lean Silmaril/Proofs/SSA/ThreadCounterexamples/*.lean
do
  name=$(printf '%s' "${f%.lean}" | tr / .)
  SILMARIL_REPLAY_MODULE="$name" lake env lean tools/compiler-explorer/Replay.lean || exit 1
done
```
