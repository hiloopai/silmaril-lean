# Comparing BPF verifier algorithms

Two executable checkers decide whether a given finite candidate pool contains an
inductive certificate. They agree even on incomplete pools, duplicate candidates,
cycles and unreachable invalid states. On [Extended programs](Extended.md) and
[ISA bytecode](ISA.md), each checker is sound and complete relative to the other
for any fixed candidate producer.

The [definitions](../../../Silmaril/Machine/BPF/Comparison/Defs.lean) and
[theorems](../../../Silmaril/Machine/BPF/Comparison/Thms.lean) live in
`Silmaril.Machine.BPF.Comparison`.

## What the checkers decide

`Within entry step pool` means that some list of members of `pool` passes
[Verifier.checkCert](Verifier.md). It must contain the entry and all successors
of every member. Transfer failure invalidates a member. Empty successor lists are
allowed. The pool itself may fail this test.

* `pruneCheck` repeatedly removes states whose transfer fails or whose successors
  are missing. It accepts if the entry survives. A shrinking round removes at
  least one list element. Every contained certificate survives every round.
* `workCheck` starts at entry, follows successors with the existing worklist,
  checks the resulting certificate and verifies that every discovered state
  belongs to the pool. It computes its search budget from the pool.

`pruneCheck_iff` and `workCheck_iff` characterize both algorithms by `Within`.
`pruneCheck_eq_workCheck` proves equality of Boolean results. For a fixed
`Producer` mapping programs to pools, `pruneProgram_exact` and `pruneBytes_exact`
give soundness and completeness relative to the corresponding forward checker.
Both byte checkers require the same wire order, profile and features and reject
when decoding fails. The producer needs no correctness proof.

## Connection to unrestricted search

`verify_exists_iff` proves that the original `Verifier.verify` accepts at some
budget exactly when a finite certificate exists. `check_exists_iff` and
`checkBytes_exists_iff` give this result for [Safety](Safety.md), including
successful decoding in the byte case. Acceptance is monotone in fuel.

For a pool containing a certificate, a sufficient number of removals from the
worklist is **one plus the total number of outgoing edges in the pool**.
Count duplicates, including repeated successors. A failed transfer contributes
zero. The [worklist proof](../../../Silmaril/Proofs/Machine/BPF/Comparison/Work.lean)
reserves the edge count of each unvisited node. Processing a new node spends
its reserve to enqueue its successors. Processing a duplicate enqueues nothing.
Either pop decreases the sum of queue length and remaining reserves by one.

For Safety, `check_of_certificate` and `checkBytes_of_certificate` give the
simpler bound **1 + 2 × certificate length**, since each instruction has at most
two abstract successors. These are sufficient bounds. The original checker can
accept sooner if its discovered nodes already form a certificate.

An arbitrary pool can omit reachable states. At sufficient fuel,
`pruneCheck_iff_verify` characterizes pruning by unrestricted acceptance **and**
containment of the discovered nodes in the pool. For the pool `discovered n`,
`prune_discovered` and `pruneBytes_discovered` identify pruning exactly with
the fixed original checker at fuel `n`, including when fuel is insufficient.
`checkBytes_of_prune` converts acceptance with any producer to an explicit
budget for `Safety.checkBytes` and hence its VM guarantees.

## Limits and checking

`deadArm` sets R0 to zero, branches on equality with zero and skips an
instruction reading unset R9. The [strictness proof](../../../Silmaril/Proofs/Machine/BPF/Comparison/Strict.lean)
shows that every VM execution with at least three steps exits with zero.
The abstract transfer follows both branches, so no finite certificate exists.
`check_incomplete` proves failure of completeness relative to VM fault freedom
at every budget. There is no claim of Linux completeness, termination of accepted
programs or a uniform search bound for arbitrary transfers without a certificate.

The comparison uses the Safety profile and the existing decoder for
[RFC 9669 §§3–5](https://www.rfc-editor.org/rfc/rfc9669.html#section-3) and
[Linux v6.18 UAPI](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h).
The [vectors](../../../Silmaril/Machine/BPF/Comparison/Tests.lean) include
a literal bytecode loop, backward propagation of failures and an example
attaining the edge-count bound.

```sh
lake --wfail build +Silmaril.Machine.BPF.Comparison.Thms +Silmaril.Machine.BPF.Comparison.Tests
lake env leanchecker --fresh Silmaril.Machine.BPF.Comparison.Tests
```
