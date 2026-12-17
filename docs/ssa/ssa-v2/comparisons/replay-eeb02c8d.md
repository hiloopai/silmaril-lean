# Can a deterministic SC pool replay observations after it finishes?

**On the standard heap, refinement reverses below a deterministic
upper thread that cannot diverge.** Silmaril proves
[Neel Krishnaswami’s exact `Pool.DetConv`](../krishnaswami-det-conv.md).
His §7.14 proposes a stronger property of individual pool executions
for machines where a deterministic thread may have no single base
tree as a bound. The [Lean follow-up](#which-steps-does-krishnaswami-prove)
reduces the argument to sequencing, loops and induction.

## What changed in the manuscript?

[Neel Krishnaswami][credit], *ssa-v2*,
`notes/concurrent/invariant-safety.md` §§7.13–14.

| Revision | Claim or change |
| --- | --- |
| `990f4482dfe327f5a27021e26ae4f34469b577f9` | Lean defines inductive `DetR` and the proposition `DetConv`. The standard SC soundness theorem can take `DetConv` as a premise for deterministic choice. |
| `64f20713c8112010468463a5306e49e4acf802cb` | Only links in `notes/concurrent/lean.md` change. |
| `7b691110cf1b4674d6bfa5a0a45aeaf3c4f6554a` | §7.14 proposes `DetThru`. Replay an observation from any silent end, up to renaming. |
| `eeb02c8ddbaf9f1044e4d16e05d08fde39321044` | In (H7), Krishnaswami retracts the split (K2) and strengthens the induction hypothesis. The lower thread in T2 must also be unable to get stuck. |

All four revisions have Lean tree
`6f3bb770daa9763c29d761b19701a7cebc10ff17` (866 modules).
The last has notes tree `08f4ebe1a88aeaf011dbe0556014e3c07c4f6e85`
(45 notes). The SHA-256 of the revised invariant-safety note is
`1b0191202f7e007b9558bdd7ebbcfa48e17e8d9aea62869e17b9fd9a43014a1f`.
See the [living ledger](../current.md#two-definitions-of-determinacy)
for subsequent proofs.

## Why the split fails

In (H7), the prefix forks a child that waits for a lock held by the
parent. The parent returns the child’s handle. The continuation
releases the lock and joins the child. The sequence can finish. At
the principal return the pool still contains a child, and running
the prefix alone can leave that child waiting forever.

This hand example invalidates the proposed decomposition of a given
silent execution into two complete silent executions. It supplies
no deterministic prefix refuting (C). A replay condition quantified
only over silent ends of the prefix may hold vacuously here.

The revised `DetThru` asks for two facts at each fitting start.

1. If the pool can finish beside the observer, it can also finish
   using only internal steps. This silent completion puts the result
   and part in the outbox, leaves no thread, and restores the
   original table and run token.
2. From **every** such completion, `ShLe` transfers the observations
   of the initial pool. Finite observations allow a permutation
   fixing the names known at the start. Infinite marked interaction
   must transfer too.

For sequencing, the [resumption observer](run-cong-bind.md#how-the-return-is-handled)
runs the continuation. The first fact would let the proof choose
a silent completion of the prefix even when the given execution
interleaves child and continuation steps. The second would allow
replay from that choice.

## Seven steps of §7.14

Krishnaswami lists T1–T7 as **hand claims** at `eeb02c8d`. These
numbers are local to §7.14. None is a theorem about `DetThru` in
the Lean tree at that pin.

| Step | What the argument must establish |
| --- | --- |
| T1 · Base tree | Replay from any specified silent completion of a supported deterministic base tree. [Existing replay](deterministic-pools.md) can choose a completion. Match names, result and state at the specified one. |
| T2 · Refinement | Transfer both clauses down the return order, given that the lower program cannot get stuck. |
| T3 · Reservation | Forget private names, retaining support of the tree and part at the smaller reservation. |
| T4 · Sequencing | Transport the comparison through the split and merge simulations after renaming a resumed observer. Apply the prefix existence clause before selecting a continuation. |
| T5 · Loop | Use finitely many rounds for a chosen end while allowing the observation to be replayed to be infinite. |
| T6 · Induction | Obtain both clauses for every supported inductively deterministic thread and supported part. |
| T7 · Reversal | Use replay, nonblocking and absence of divergence beside a motionless observer to reverse the five comparisons. |

## Which steps does Krishnaswami prove?

At `54a6cc9d1e617a33fcd017ce324b6fc3eac4483d` he adds four
modules under `lean/SSA/SC/Thread/`. The new `DetThru` checks the
two clauses above at **named**, fitting starts. Its `Cfg.done`
preserves the initial table and token and has only the main result
in the outbox. The entries below identify **source declarations**.
See the [ledger](../current.md#two-definitions-of-determinacy)
for public imports.

| Row | Source declaration | Hypotheses or change from the hand argument |
| --- | --- | --- |
| T1 | `DetThru.thrF` in `DetThruThr` | A supported base tree, deterministic on the owned world. Assumes W1, equivariance of machine and formulas, no invention of names, local actions and I0. |
| T2 | `DetThru.of_le` in `DetThruOrder` | Requires nonblocking of the **lower** tree. |
| T3 | `DetThru.forget` | The smaller reservation supports the tree. The separate bound on the support of the part disappears from T3 and the proposed T6. |
| T7 | `DetThru.conv` | Requires nonblocking of the **upper** tree. Initial nondivergence is quantified over all environments and larger reservations, with no fitting-start restriction. |
| T8 | `DetThru.done_unique` | Two silent completions from one fitting start agree on both result and returned part up to one permutation fixing the initial names. |
| T9 | `Machine.Sched.not_detThru` in `DetThruFlip` | Given a fitting start, the two results of the scheduler’s choice defeat T8. |

T2, T3 and T7 use W1 and equivariance of the machine and formulas.
T9 also uses no invention and I0. **T4–T6 remain open in this
source.** T7 assumes replay. T9 excludes replay. Using either
result to draw the corresponding conclusion about inductive
determinacy on an arbitrary machine still needs T6.

The root reaches 870 modules in Lean tree
`b0e8a9426031634f558b21002efee970bc22342e`. The notes tree
`148e27dd7e7edb817710958dabfc71d4245ec9b7` includes the
[separate proposal for total triples](../current.md#total-triples-on-runs).
The SHA-256 of the invariant-safety note at this pin is
`06bda6ca8b3aeffa0b986fa5665011487e533b9a93761875078da2bb05a6e6ba`.

## What the standard heap proves independently

The note calls equivalence with decision 66 conjectural. Silmaril’s
[`DetR.standard_iff`](../krishnaswami-det-runs-thread.md) proves it
for every nominal result type and reservation. It requires neither
termination nor a fitting start. The [single-witness converse](../krishnaswami-det-conv.md)
then uses only initial nondivergence at fitting quiet starts.
`DetConv.standard` supplies the exact proposition of the source,
whose premise excludes initial divergence beside **all** environments.
This route does not require the seven-step replay argument.

The [earlier composition laws](../determinacy-closure.md) are
additional hypotheses on other models. Two [hand examples in
§7.11](soundness-26b65f27.md#deterministic-witnesses) need a simulation
that lets the continuation use the **name of a destroyed lock**.

- (D1) argues that a private reservation can be necessary. The
  proposed stamp does nothing if the owned cell is missing. Adding
  that cell as a frame can then change the frame. A local version of
  the example must address this case.
- (D6) proposes a loop with no **single** finitely supported bound.
  Each round releases a fraction of a resource and needs more
  distinct names to do so. The model laws and the round comparison
  still need formal proofs. Inductive determinacy allows the bound
  and its reservation to vary by round.

Neither example refutes reversal under the stated model laws.

## A test that needs no converse

A proper lock share already rules out inductive determinacy under the
hypotheses below. A stationary observer can hold the rest of the lock
and block the acquisition, whatever the continuation does.
Krishnaswami proves that supported deterministic threads cannot block.
Silmaril supplies the [fractional lock test](../run-effects.md#whole-and-shared-acquisition).
This argument says nothing about a **whole** lock that remains held
at the end, where §7.14 (H6) appeals to the final table.

Save the following public client as `Shared.lean`.

```lean
module
public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.Thms
public import Silmaril.SSA.RunEffects.Locks.Thms
public import Silmaril.SSA.RunEffects.Reservation.Thms

open SSA SSA.Pool SSA.Nom SSA.SepAlg SSA.RunEffects
open scoped ProdAlg

universe u

/-- Even without reversal, a proper lock share can exclude inductive determinacy. -/
public theorem properShare {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F]
    {S : ActSig.{u}} [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)]
    [∀ k, Nominal A (S.Ret k)] [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
    (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
    (hs : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h0 : ∀ a w, M.step a w ≠ some ∅) {D : Finset A} {c : Tree (thrSigF A F S).R X}
    {x : ℚ} (hx : 0 < x) (lt : x < 1) {R : F} (hr : Precise sem R) {ℓ : A}
    (hc : Supports (↑D : Set A) (acquireN ℓ c)) :
    ¬ V4b3f8f5b.SC.Pool.DetR M sem D (acquireN ℓ c) (cell W ℓ ⟨x, false, R, hx, lt.le⟩) :=
  fun det => not_nb_share hx lt hr
    (Reserved.NbR.iff_nb.mp (V4b3f8f5b.SC.Pool.DetR.nbR hw hp he hi hs h0 hc det))

#print axioms properShare
```

```sh
lake build --wfail +Silmaril.SSA.KrishnaswamiDetRuns.Thread.Thms +Silmaril.SSA.RunEffects.Locks.Thms +Silmaril.SSA.RunEffects.Reservation.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true Shared.lean
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
