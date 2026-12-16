# Typed SSA rewrites on release/acquire executions

**Neel Krishnaswami** wrote *ssa-v2*, including the concurrent λ_lab calculus,
the heap and release/acquire (RA) machines, and the examples. See the
[notice](../../../NOTICES/KrishnaswamiSSA/README.md) for the pinned port at
`80df7eaef18731316a51ccf036a32b6eb662b033` and third-party attribution.
This is a new Silmaril comparison using [typed equation soundness](ssa-outer-soundness.md)
and the [scheduler bridge](../ssa-ra-model-bridge.md). Neither dependency
imports this extension. No pinned rules or machines change.

Import [`Silmaril.SSA.OuterSoundness.RA.Thms`](../../../Silmaril/SSA/OuterSoundness/RA/Thms.lean).
Names below are in `SSA.OuterSoundness.RA`. The
[client](../../../tests/ssa/outer-soundness-ra/Client.lean) includes a rewrite
inside a typed context and a possible completion from every finite spin prefix.

## What a client can replace

Use `closed eq e hp` for a pinned `Ref.CDer` region equation under the
standard specifications, effects and heap axioms. Both flags work, including
all 15 outer law constructors and derivations using either inner effect rule.
For `CDerOn` use `eq.toCDer`. The RA scheduler runs the erased denotations.
The starting conditions are independent of the equation flag.

1. `Entry root m h g` requires a well-formed RA history, a separation split
   `Join h g m.heap`, and visibility of the latest messages of **owned** cells
   at the root view. The outside frame need not be current. `Entry.empty`
   works on any well-formed memory with empty ownership.
2. The precondition must hold on `((h, emp), o)` for some obligation token
   `o`. The scheduler starts with no other threads or locks.
3. For open terms, use `regions (OuterSoundness.standard eq)` or
   `labels (OuterSoundness.standard eq)`. The environment and incoming
   label value must have support within `insert root (supp m.heap)`.
   `context eq ctx` instead discharges the equality for the entire plugged
   term using pinned `CCtxDer`. A hole can own tokens created inside the
   program. Only the initial pool must have empty tokens.

The result is an `Agreement`. Both executions have a visibility certificate
at every reachable prefix by `RAModelBridge.run_certified`. Both exclude
reachable faults. Their `out` sets coincide. `Agreement.match_exit` takes an
actual finite execution to a matching execution observing the **return and
whole projected heap**, modulo renaming private names. Use `.symm` for the
reverse direction. `.diverges` compares may-divergence and `.correct`
transports a framed partial postcondition. `same_projection` and `.trans`
also permit different histories with identical projected start states when
each has its own certificate and fault freedom.

## Why the transfer works

| Pinned source and existing comparison | Additional result |
| --- | --- |
| `notes/concurrent/theorems.md` T2–T4, `lean/SSA/Conc/{Rules,CtxSound,EqPool}.lean` | `context`, `regions`, `labels` specialize typed pool equality. `correct` and `total` accept all standard typing rules, including the effect rules excluded by the bridge’s generic syntactic entry points. |
| `lean/SSA/Thread/PoolAdequacy.lean`, D13 | `pool` uses `Pool.Equiv.out_closed` with the same still frame on both sides. Heap W1 accounts for all names in both heap fragments. |
| `notes/lab-assertions-par.md` §9, `notes/lab-assertions-fork.md` §7, `lean/SSA/Model/RA*.lean` | Each safety proof gives `safeD_certified`. The bridge projects and realizes runs. Its `out_eq` and `faults_iff` give the comparison on RA executions. |

The protocol copies the view at fork, merges it at join, publishes it at
lock creation and release, and collects it at acquire and destruction.
Detach does not collect a view. Retired allocation histories remain available.
Heap-changing ghost steps reset the baseline. The bridge relates its live
data accesses and word instructions to Krishnaswami’s RA machine. The
observations omit histories, timestamps, thread ids used internally,
interleavings and individual probes. Equality of outcomes alone gives no
equivalence of deadlock, fairness, prefix completion or effect predicates.
Total typing must separately restore the top-level obligation token.
This theorem concerns the scheduler implementations in the bridge. It
does not assert an equality on arbitrary raw RA stores, racy contexts,
C11 executions or hardware. See the separate
[moving-frame results](../../../Silmaril/SSA/RAMovingFrame/README.md).

## Lock words and the limit of divergence transfer

`Agreement.spin` compares arbitrary spin states whose decodings agree.
`.encode` initializes the words. Both exclude faults and match finite
nominal results even if probes can retry. `.spin_divergence` proves an
exact criterion. Either the common table behavior may diverge, or both
spin states must agree on the existence of a finite prefix enabling a failed
probe (`CanRetry`). The word protocol permits repeating a failed probe
forever. It discards the scratch view on failure. This criterion requires
no fairness assumption.

## Worked rewrites

* **Allocator.** Krishnaswami’s `Std/EqExample.lean` proves
  `alloc(7); read; free; exit` equal to `exit 7`. `allocator` transfers
  the equation. `allocator_returns` exhibits a run observing 7 and the
  original heap from every well-formed history.
* **Writing child.** `serial1_eq` derives fork–join elimination under the
  allocation of `Std/Example.lean`. The child writes 1 before the parent
  reads and frees. `serialize` compares the original with the inlined
  writer. `serial_total` uses a new total derivation. `serial_value`
  proves that an exit exists and every exit returns 1. The proof compares
  to the bridge’s initialized history and uses invariance of numerals
  under renaming.
* **Private and shared locks.** `privateLock_eq` removes a fresh empty
  lock acquired and released twice, then destroyed. `privateLock_der`
  preserves the safety mode. `shared_lock` and `shared_lock_total` apply
  this to the allocating parent and writing child of `Std/ExampleLock.lean`.
  The shared lock and its invariant remain intact.
* **Checked counterexample.** Apply the same outer law to `exit 7`.
  `lock_erasure` gives table agreement. `privateLock_retry` constructs
  creation, successful CAS and release from an initially empty lock table.
  The next probe can read the held message at time 1 after the release at
  time 2. `spin_separates` proves unfair divergence on the left and
  excludes it on the right. The example needs no competing thread.

## Reproduce

```sh
make check CHECK_TARGETS=+Silmaril.SSA.OuterSoundness.RA.Thms
lake env lean -DwarningAsError=true tests/ssa/outer-soundness-ra/Client.lean
lake env lean -DwarningAsError=true tests/ssa/outer-soundness-ra/Audit.lean
lake env leanchecker --fresh Silmaril.SSA.OuterSoundness.RA.Thms
```

The audit includes the parent topic in the transitive proof closure. To
audit only the parent import separately, exclude the optional RA subtree
from the parent’s directory enumeration.
