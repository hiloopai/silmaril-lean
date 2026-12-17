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

To **compare two continuations** after the same run-valid prefix,
use Krishnaswami's [sequencing congruences](run-cong-bind.md).
They preserve all five observations of the order on runs.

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

## Can the intermediate assertion ignore private names?

Under W1, [two exact tests][criteria] eliminate the search for an
intermediate assertion. In each, ask whether the **first** program is
run-valid with the indicated [return post][predicates].

| Theorem | Existence question | Post to test |
|---|---|---|
| `indexed_iff` | Does any intermediate assertion satisfy the two J4 premises? | `resumeAt` checks the continuation at the current reservation. |
| `independent_iff` | Can it be independent of names outside `D` and the returned pair? | `uniformPost` checks the continuation at `D ∪ supp x ∪ supp r`. |

Every actual outbox entry is supported at the current reservation.
Independence lets us shrink that reservation to the visible names.
Conversely, validity there covers larger starts. Thus a **fixed**
intermediate assertion suffices whenever an independent one does.
These characterize proofs by J4. They assert no converse from validity
of the composite alone.

The tests differ even with a monotone, equivariant final post.
[`Example.private_intermediate`][separation] sequences N5 with immediate
return and asks for more than `D.card` known names. The child id is
still reserved after the join but absent from the returned pair.
The indexed assertion works. An independent one would let us replace
N5 with immediate return, contradicting
[`IndexedPosts.hidden_count`][count]. Thus **every** independent
intermediate assertion fails.

When the uniform test succeeds, the first program may be replaced
by a lower one without any independence condition on the **final**
return post. In addition to the `bind` hypotheses, `bind_of_le`
uses [Krishnaswami's H3](../krishnaswami-runs.md) and a growing stop
post. `bind_of_order` uses the [no-fault order and stop reflection](stop-transfer.md).
[Reordering a total local prefix past a fork](reorder.md) is one
source of comparisons in that order.

## Public clients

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

For the impossibility result, save as `Private.lean`.

```lean
import Silmaril.SSA.Refinement.RunBind.PrivateNames.Examples

open SSA SSA.Nom SSA.Refinement SSA.Refinement.Outbox.N5
open scoped SSA.ProdAlg

example {A : Type} [DecidableEq A] [Infinite A] {D : Finset A} {l : A} (hl : l ∈ D) :
    let M := (Std.modelD16 A).Mt
    let Q := IndexedPosts.atLeast (D.card + 1)
    let d : PUnit → Outbox.N5.Code A := Tree.ret
    ¬ ∃ Mid, Outbox.Independent D Mid ∧
      Pool.ValidRuns M Std.Fml.sem Mid (fun _ => ∅) D (wide l) (part l (.num 0)) ∧
      ∀ B x r, D ⊆ B → supp x ⊆ B → supp r ⊆ B → (x, r) ∈ Mid B →
        Pool.ValidRuns M Std.Fml.sem Q (fun _ => ∅) B (d x) r :=
  fun h => (RunBind.Example.private_intermediate hl).2 ((RunBind.independent_iff Heap.w1).mpr h)

#print axioms SSA.Refinement.RunBind.independent_iff
#print axioms SSA.Refinement.RunBind.Example.private_intermediate
```

```sh
a=Silmaril.SSA.Refinement.RunBind.Examples
b=Silmaril.SSA.Refinement.RunBind.PrivateNames.Examples
lake --wfail build "+$a" "+$b"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
lake env lean -DautoImplicit=false -DwarningAsError=true Private.lean
lake env leanchecker --fresh "$a"
lake env leanchecker --fresh "$b"
make check CHECK_TARGETS="+$a +$b"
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
[criteria]: ../../../../Silmaril/SSA/Refinement/RunBind/PrivateNames/Thms.lean
[predicates]: ../../../../Silmaril/SSA/Refinement/RunBind/PrivateNames/Defs.lean
[separation]: ../../../../Silmaril/SSA/Refinement/RunBind/PrivateNames/Examples.lean
[count]: ../../../../Silmaril/SSA/Refinement/IndexedPosts/Thms.lean
