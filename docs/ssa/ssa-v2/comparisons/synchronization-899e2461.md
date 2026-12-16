# Thread and lock rules for partial SC triples

**A thread can join a child or acquire a lock using the resource promised
by its formula.** Prove the continuation valid for every such resource
beside the frame. It may itself start threads. It needs no threadwise
safety proof.

[Neel Krishnaswami][credit] gives six hand arguments in *ssa-v2*,
`notes/concurrent/invariant-safety.md` §1.5 at
`899e2461a94d6d3108c5cbcc73d59fafacb5d69e`. The independent
[Silmaril proofs][api] give the corresponding clauses of
`Ref.SafeRel` for [`livePart`](run-validity-bridge.md). This relation
checks sequentially consistent (SC) pool runs, with an empty stop
post for the principal thread. **All six conclusions are partial.**
A join can wait for a child and an acquisition can wait for a lock.

## Choose a rule

In `SSA.Refinement.RunSync`, each rule keeps a separate frame `F`.
The table describes the other resources before the node and at the
start of the continuation.

| Rule | Before | Continuation |
| --- | --- | --- |
| `join` | Handle with child formula `Q` | Resource satisfying `Q` |
| `detach` | Handle whose formula admits only the empty part | Frame alone |
| `newlock` | Resource satisfying `R`, precise wherever the framed precondition is inhabited | Full lock share, with the name bound in the extended environment |
| `acquire` | Lock share `0 < x ≤ 1` | Held share, protected resource and the lock level added to the obligations |
| `release` | Held share and protected resource | Lock share, with the lock level removed from the obligations |
| `destroy` | Full lock share | Protected resource |

The parameter `tot` on three rules controls side conditions. When
true, creation on inhabited inputs and release exclude held locks in the protected
resource and acquisition checks the level bound. It does not turn
`livePart` into a termination predicate.

**Proof.** Use Krishnaswami’s SC safety clause for the node followed
by an immediate return. Every fitting pool has a good table, so the
part actually obtained from a stopped child or a free lock satisfies
its formula. [H2 and sequencing](interpreted-actions-2920f0f3.md)
then pass that part to the continuation. The general theorem `node`
encodes the reply as a typed value and decodes it at resumption.
Both maps respect renaming and decoding undoes encoding. For creation
the intermediate post restricts the lock value to the image of the
name map. For the other five rules the reply is unit.

## Create a lock and recover its resource

Save this as `Client.lean`. After destruction the continuation still
has a variable for the lock name. The assertion gives it the original
resource and frame in that extended context. The four model premises
are those of `safety.md` §4.1. W1 says that joining two parts takes
the union of their name supports. No effect algebra, equation axioms
or global progress hypothesis are needed.

```lean
module

import Silmaril.SSA.Refinement.RunSync.Thms

open SSA SSA.Ref SSA.Refinement SSA.Refinement.RunValidity.Bridge
open scoped SSA.ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : ModelD16 A S W} {T : ThrModelD16 I}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}

example (he : I.mach.Equivariant) (hw : NomSepAlg.W1 A W)
    (hi : I.mach.NoInvent) (hl : ∀ a, I.mach.LocalAct a)
    {R : FmlInD16 T Γ} {F : CAssnD16 T Γ}
    {d : CTm9BA T (.base T.lck :: Γ) ξ.c l .reg}
    (prec : ∀ γ, ((R.assn.star F).sat γ).Nonempty → Precise T.sem (R.at γ))
    (next : (livePart T).ValidReg L.wk d (R.wk.assn.star F.wk)) :
    (livePart T).ValidReg L (.newlock R (.destroy (.var .z) d)) (R.assn.star F) := by
  refine SafeRel.ValidReg.newlock (RunSync.newlock he hw hi hl (tot := False))
    prec False.elim ?_
  exact SafeRel.ValidReg.destroy (RunSync.destroy he hw hi hl) next

#print axioms RunSync.node
```

```sh
m=Silmaril.SSA.Refinement.RunSync.Thms
lake build --wfail +$m
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$m"
```

## What Neel Krishnaswami proved at this revision

Since [`2920f0f3`](interpreted-actions-2920f0f3.md), seven commits
change six of the 45 notes. Seven Lean files are new and seven change.
The Git trees are `5fcfbd2fde73d5d1630012b57e510ff5f88c5288` for
`lean/` and `7065c06746b2f43f04b3df9167f4433dc2683770` for `notes/`.
The names below refer to the source. The client above continues to
use the earlier indexed API.

**SC triples.** In `invariant-safety.md` §4 all pool laws J0–J6
are now proved. Two details matter when posts depend on known names.

- **J4** (`PoolValidSeq`). `ValidRuns.bind` checks the continuation
  at each larger reservation supporting the returned value. No post
  must be monotone. Silmaril’s independent [`RunBind.bind`](run-bind.md)
  only asks about pairs whose returned **part** is known there too.
  For `ValidRuns.ret` the pair must satisfy the return post at
  **every** larger reservation because it can stay in the outbox.
- **J6** (`PoolValidLoop`). `ValidRuns.dagger` uses run-valid rounds.
  Only the exit post must grow with the reservation. The restart
  invariant and stop post need no monotonicity. `cut_reach_spare`
  fixes a final pool before choosing how many rounds to leave.
  The independent [loop comparison](context-order.md) also matches
  joint deadlock at the same observer endpoint. Matching two loops
  has different premises from validating one.

**Refinement.** In `refinement.md` §§4.11–12, O1 is complete.
The local-first proof uses absence of faults on runs for the pool
and still requires total safety of the local tree.
`ShowsLe.bind_left_poolLe` needs a sound lower composite and support
on both sides. It compares four observations. The independent
[five-observation prefix rule](context-order.md#replacing-the-prefix-of-a-sequence)
puts both composites in its domain. The proposed change of order
and its laws (O2–O3), and assembling the run clauses and subsumption
into a calculus interface (O4), are separate from J0–J6.

**Atomic release–acquire.** In `ra/cas.md` §8.2 item 9,
`ra/README.md` and `lean.md`, compare `GhostMach`, `RelabelX`,
`GhostWorld` and `GhostStage` with [mixed safety](mixed-safety.md).
Krishnaswami now proves preservation and reflection for embedded
atomic trees, world adequacy and the node theorem `aSafeW_observe`.
It requires functionality and `NoCell`. Deleting protocol cells
must preserve membership at the **same reply**. Silmaril independently
proves the guarded typed clause, recovery of the heap machine,
no invention and view growth. Its counterexample refutes the
unguarded clause on arbitrary holdings. Reachability is a separate
question.

**Calculus design.** In `signature-proposal.md` §1.7 the further
change of designated sorts (B3′) and typing with resource exchange
(B4b) remain proposals. The [lift of an ordinary specification](interpreted-actions-2920f0f3.md#what-changed-in-the-source)
has empty transfers. A CAS exchanging resources with a shared
protocol needs its own rule.

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/Refinement/RunSync/Thms.lean
