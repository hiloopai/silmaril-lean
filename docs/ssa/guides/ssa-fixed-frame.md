# Fixed frames in Neel Krishnaswami’s two-thread SSA semantics

Two local threads that never block and agree in every fixed frame have
the same pool outcomes beside any peer with a persistent invariant. The
peer may block or inhale resources. Moving-frame agreement is strictly
stronger than agreement in these two-thread tests.

Neel Krishnaswami states both results in *ssa-v2*,
`notes/lab-assertions-par.md` §7.4(c,d), lines 548–556, at revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[attribution and source notice](../../../NOTICES/KrishnaswamiSSA/README.md).
Krishnaswami supplied the semantics, sequentialization theorems and
token machine. Silmaril adds the proofs and public API below. The
[underlying SSA development](ssa-krishnaswami.md) is unchanged.

## What a test observes

Import `Silmaril.SSA.FixedFrame.Thms`. Names in this guide are relative
to `SSA.FixedFrame` unless otherwise qualified.

[PoolAgree](../../../Silmaril/SSA/FixedFrame/Defs.lean) compares two ordered
pools at world `w` with known names `D`.

- `safe` and `safe'` exclude a faulting next action of either thread at
  every configuration reachable by `Machine.PReaches`.
- `exits` compares `PExitsTo` for every nominal outcome, including both
  return values and the final world under name restriction.
- `div` compares `PDiv`, the existence of a divergent run. A thread at
  `⊥` or an infinite run witnesses divergence. A blocked run contributes
  no outcome.

`Beside M s c c' h` quantifies over the peer's result type, persistent
invariant, tree and part `k`, every outer frame `u` with
`w = h · (k · u)`, and each `D` extending `s` that supports the peer
and contains the names of `w`. On threads with persistent invariants
at `h`, this is an equivalence by `Beside.refl`, `.symm` and `.trans`.

## Replacement in §7.4(c)

[Theorems](../../../Silmaril/SSA/FixedFrame/Thms.lean) ·
[Sequentialization proof](../../../Silmaril/Proofs/SSA/FixedFrame/Sequential.lean) ·
[Pool and scheduler proofs](../../../Silmaril/Proofs/SSA/FixedFrame/Pools.lean)

| Declaration | Result |
| --- | --- |
| `par_congr_at` | A single equality `M.out c w = M.out c' w` suffices for this pool when `D` supports all three trees and contains the world's names. |
| `par_congr` | Given a common support `s` of the alternatives, `M.Agree c c' {h}` implies `Beside M s c c' h`. |
| `Beside.of_not_faults`, `Beside.of_safe` | Use a peer whose actions satisfy `PersAct` and which is fault-free on its own part, or has a `Machine.Safe {emp}` judgment there. |
| `PoolAgree.swap`, `PoolAgree.inter` | Exchange both slots, or read off equality of the scheduler's `out` when the names are known. |
| `agree_inter` | Lift agreement on `P` to scheduler agreement on `star P Q` in both orders, with the peer's invariant on `Q`. |

The replacement theorems require an equivariant machine, `NoInvent`
and `NomSepAlg.W1` (the support of a join is the union). Each alternative
has a `LocalInv` at the same part and satisfies `Unblocked` throughout
that invariant. The invariants can differ. The peer's `PersInv` is the
first invariant of §6.4. It excludes faults, preserves the frame and
transfers steps when the old and new parts both fit. Safety alone on an
arbitrary machine does not supply that transfer law.

The proof runs the local thread first on each side. It adapts
Krishnaswami's `lean/SSA/Par/Seq.lean` and `SeqDiv.lean` to raw pools
without a `Machine.Sched` action. It uses `pExits_iff_seq` for exits,
`PDiv.seq` and `DivD.pDiv_of_seq` for divergence, and
`Run/Prefix.lean`'s `out_bind_congr` for the common continuation.
Freshening preserves the restricted exit. The peer's part survives the
local exit, so a fault cannot mask the observations in either sequential
`out`. Only the divergence argument needs `Unblocked`.

## Strictness in §7.4(d)

[Token API](../../../Silmaril/SSA/FixedFrame/Token/Thms.lean) ·
[Proof](../../../Silmaril/Proofs/SSA/FixedFrame/Token.lean)

`beside_of_agreeNom` uses Krishnaswami's `Par/AlongNom.lean` theorem
`par_congr_nom` for the forward implication on persistent threads.
`Token.strict` refutes the reverse implication for **every** finite
name bound, on his `Machine.DetCounter` from `Thread/PsiRoLaws.lean`
and `Thread/DetCounterDiv.lean`.

At the held token, `⊥` keeps it and `freeBot` gives it up before
diverging. `Token.local_unblocked` supplies their invariant.
`Token.agree_bot_freeBot` uses `oneOut_freeBot` and the release step.
Only the absent frame fits the held token. Krishnaswami's
`not_agreeNom_bot_freeBot` detects that a moving environment can
take the token only after the release.

`Token.pools` shows that every peer safe on the absent part yields
fault-free pools with divergence and no exits, even without a name
bound on the peer. `Token.take_progress` exhibits a peer that returns
after the release but cannot return beside `⊥` in any world.

This is strictness for the two-thread outcome tests of §7.4. Intermediate
progress, fairness and arbitrary nested or spawning program contexts
are outside that observation. The example uses the source's single
token and divergence tree for the cell and endless loop.

## Check the public interface

```sh
make check CHECK_TARGETS='+Silmaril.SSA.FixedFrame.Thms +Silmaril.SSA.FixedFrame.Token.Thms'
```

```lean
import Silmaril.SSA.FixedFrame.Token.Thms

open SSA SSA.Machine.DetCounter SSA.FixedFrame

example (D : Finset Nat) :
    PoolAgree (mach Nat) D takeT ⊥ takeT freeBot Tok.held :=
  (Token.take_progress D).2.1.swap

#print axioms SSA.FixedFrame.par_congr
#print axioms SSA.FixedFrame.agree_inter
#print axioms SSA.FixedFrame.Token.strict
```
