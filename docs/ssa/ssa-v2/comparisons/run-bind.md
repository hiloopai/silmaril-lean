# Sequencing partial triples with live children

[**Neel Krishnaswami**][credit], *ssa-v2*,
`5f29657e4c03b9bd407e591ba9a912bad3c82c35`,
`notes/concurrent/invariant-safety.md` §§1.5–1.6, 4 (J4) and
`notes/concurrent/safety.md` §1.2 (seq).
**A parent can start its continuation while any number of its children
are still running.** Under the conditions below, two triples valid on
SC pool runs give a triple for `Tree.bind`. Checking the continuation
only on values and resources known *before* the first program runs is
unsound.

Krishnaswami defined the [run predicate][valid], the calculus and the
pool simulations. The predicate in `lean/SSA/SC/Thread/PoolValid.lean`
is unchanged from the [released 6e048a65 layer](../krishnaswami-validity.md).
These independent Silmaril proofs implement the sequencing sketch at
the stated revision. They use this predicate directly, also exported
as `SSA.SC.Pool.ValidRuns`.

## What has to hold at return?

Let `D` be the initial set of reserved names. The first triple takes
part `p` and promises `Mid B` at return and `Sp B` at a live principal
stop. Here `B` is the current reservation. The continuation `d x`
takes the **returned part** and promises `Post` and the same `Sp`.
The composite promises `Post` and `Sp` from `p`.

| [API in SSA.Refinement.RunBind][api] | Continuation premise |
|---|---|
| `bind` | At every `B ⊇ D`, check each `(x,r) ∈ Mid B` with `supp x ∪ supp r ⊆ B`. |
| `bind_fixed` | If `Mid` is constant, check each pair once at `D ∪ supp x ∪ supp r`. Validity there covers all larger starts. |
| `bind_framePost` | If the first triple promises `Machine.framePostD Mid f`, check `d x` on the whole `v` whenever `Join r f v` and `(x,r) ∈ Mid B`. All of `x,r,f` are known at `B`. The continuation may consume `f`. |

All three use W1 (support of a join is the union), persistent and
equivariant base actions, `M.NoInvent`, equivariant formula
interpretation and `FunSupports D d`. These are sufficient machine
and support hypotheses. [At a particular fitting start][api],
`bind_in` needs only W1, support of the composite and namedness of
the two observers `E.resume` and `E.beside` in addition to the run
premises. The global laws supply those facts uniformly. The stop token
must allow `Sp`, as in the original `ValidRuns`. Different stop
guarantees can first be widened to a common one by `ValidRuns.conseq`.

Neither program needs a threadwise safety derivation. There is no
monotonicity, support or private-name independence condition on
`Mid`, `Post` or `Sp` in `bind`. [Transfer across refinement](stop-transfer.md)
has different conditions because matching runs may know different names.
A frame **in the post** belongs to
the next program. Resources of the other threads instead contribute
to its observer part. Introducing a new frame on a triple is a
separate rule (J1).

## Why the children remain covered

1. [Project each transition][projection] onto both sides of a split.
   A step by the other side is an observer move. The current local
   fault check suffices for [splitting a sibling step](no-fault.md).
   Keep the shared table and the exact reservation on each projection.
2. [At a return][handoff], give the first projection a return step
   and let Krishnaswami's `resume_norm` collect its outbox entry.
   The whole heap is already known, so neither step adds names.
   Only the principal can return by the first triple's outbox test.
   Its id, part and optional stop token pass to the continuation.
3. [Keep both run premises][invariant]. The first still checks the
   old children. The second checks the continuation and its descendants.
   The two splits agree on which ids and results belong to each side.
   This gives fault exclusion, the outbox guarantee and the live stop
   test at **every** finite prefix, including after the principal exits.

[The calculus laws][calculus] `live_seq` and `seq` discharge
`Ref.SafeRel.Seq` for `RunValidity.Bridge.livePart` and
`RunValidity.runPart`. The existential lockset in `postP` supplies
the intermediate holding. `postP_set` lets the final post choose its
own lockset. Both region and label `slet` rules now take two run
premises. See the [stop and contract equivalences](run-validity-bridge.md).
This is partial correctness. It gives no termination, fairness, effects
or release/acquire guarantee.

## Two uses in the standard model

* [`Example.live_exit`][examples] exhibits three scheduler steps.
  Fork a child, detach its handle, return its id. The child is still
  in the pool, its table entry is gone and the parent owns `emp`.
  `valid_iff` characterizes all fixed return posts exactly. They must
  admit `(a,emp)` for **every** `a ∉ D`, even when `D` is empty.
  For the false rule take the fixed intermediate set of all handles.
  `first` proves this post and `test_inhabited` gives a test pair
  for each id in `D`. Every initially supported pair passes the
  continuation test for “return a name in D.” Yet this post fails
  for the composite (`initial_test_fails`).
* In [Krishnaswami's N5][n5] the wide fork annotation permits any
  value at the joined cell. The run post recovers the exact zero
  cell. [`Example.after_wide`][examples] uses it as a return frame
  to prefix any run-valid continuation at that cell, preserving
  even a reservation-dependent post.

## Public client

Save as `Client.lean`.

```lean
import Silmaril.SSA.Refinement.RunBind.Examples

open SSA SSA.Ref SSA.Refinement
open scoped SSA.ProdAlg

example (T : ThrModelD16 (Std.modelD16 ℕ)) : (RunValidity.runPart T).Seq :=
  RunBind.seq Heap.w1 (ModelD16.mt_persAct Std.localActD16 Heap.w1)
    Std.mt_equivariantD16 Std.mt_noInventD16

example {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
    {S : Sig} {I : ModelD16 A S W} {T : ThrModelD16 I}
    {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
    {L : LTyRD16 T.parts Γ l} {K : LTyRD16 T.parts Γ k}
    {t : CTm9BA T Γ ξ l (.lab k)} {r : CTm9BA T Γ ξ k .reg} {P : CAssnD16 T Γ}
    (hw : NomSepAlg.W1 A W) (hm : ∀ a, I.Mt.PersAct a)
    (he : I.Mt.Equivariant) (hi : I.Mt.NoInvent)
    (first : RunValidity.Region K r P) (next : RunValidity.Label L t K) :
    RunValidity.Region L (.slet t r) P :=
  SafeRel.ValidReg.slet (RunBind.seq hw hm he hi) next first

open RunBind.Example in
example : ¬ SC.Pool.ValidRuns (Std.modelD16 ℕ).Mt Std.Fml.sem
    (fun _ => returns ℕ ({0} : Finset ℕ)) (fun _ => ∅) {0} (program ℕ) (Std.statePart Heap.empty) :=
  (initial_test_fails (D := {0})).2

#print axioms SSA.Refinement.RunBind.bind
#print axioms SSA.Refinement.RunBind.seq
#print axioms SSA.Refinement.RunBind.Example.valid_iff
#print axioms SSA.Refinement.RunBind.Example.after_wide
```

```sh
root=Silmaril.SSA.Refinement.RunBind.Examples
lake --wfail build "+$root"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$root"
make check CHECK_TARGETS="+$root"
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[valid]: ../../../../Silmaril/SSA/KrishnaswamiValidity/Thread/PoolValid/Defs.lean
[api]: ../../../../Silmaril/SSA/Refinement/RunBind/Thms.lean
[projection]: ../../../../Silmaril/Proofs/SSA/Refinement/RunBind/Projection.lean
[handoff]: ../../../../Silmaril/Proofs/SSA/Refinement/RunBind/Handoff.lean
[invariant]: ../../../../Silmaril/Proofs/SSA/Refinement/RunBind/Invariant.lean
[calculus]: ../../../../Silmaril/SSA/Refinement/RunBind/Calculus.lean
[examples]: ../../../../Silmaril/SSA/Refinement/RunBind/Examples.lean
[n5]: ../../../../Silmaril/SSA/Refinement/Outbox/N5.lean
