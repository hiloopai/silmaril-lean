# Sail and the axiomatic x86 lattice

This new Silmaril proof connects the V2 handlers and
[concurrent LambdaSSA blocks](../BlockBridge/README.md) to the existing
[x86 candidate construction](../../../../../X86/MemoryModel/OpAx/Thms.lean)
and [model inclusions](../../../../../X86/MemoryModel/Lattice/Thms.lean).
See those modules for sources. This comparison is independent of Neel
Krishnaswami's *ssa-v2* (`80df7eaef18731316a51ccf036a32b6eb662b033`).

## Observation and guarantees

`Projects` retains each natural-numbered thread's list of events, including
addresses, widths, byte values, repetitions and MFENCE positions. It forgets
the order between threads, propagation and private control steps. `lanes`
constructs such a table using the largest ID plus one for nonempty words.
The empty word has an empty table. Threads beyond the table have empty words.
The endpoint is a partial byte heap with all FIFOs drained. Buffers also start
empty. No progress or fairness assumption is used.

* `run_of_execution` expands each weak machine step into flushes and one
  primitive instruction, consuming the head of the corresponding row.
  `extract_run` builds a compatible global word and retains trailing flushes.
* `tso_candidate` applies to every finite successful Sail V2 x86 control
  run with natural thread IDs and an empty-buffer endpoint. `lattice_candidate`
  gives one candidate explaining the same reads and heap under axiomatic TSO,
  RA and plain catch-fire. `sc_to_tso_candidate` starts instead from Sail SC.
* `blocks_iff` characterizes drained TSO observations in both directions,
  including the returned values of every thread. It uses `BlockBridge.schedule_iff`
  to turn the recovered interleaving into actual typed Sail requests. An
  arbitrary control graph may constrain cross-thread order, so the converse
  is specific to the interleaved blocks.
* `sb_separates` realizes the existing two-zero store-buffering candidate
  with these blocks and excludes any SC explanation of the same observation.

## Boundaries

For the forward candidate construction, overlapping footprints of one thread
must coincide. Different threads may overlap arbitrarily. See
`OpAx.partialForward_not_explained` for the counterexample with a one-byte
store forwarded into a two-byte load. For blocks, `block_shape` proves
this condition, the thread-ID condition and RMW sizing directly from the
instruction interpretation. The reverse implication requires initial mapping
of all accessed bytes because axiomatic reads default missing bytes to zero.

The handlers admit successful ordinary accesses and MFENCE. They exclude
locked RMW, weak fences, aborts and capability tags. TSO commits a store as
one span. `RmwPaired` is part of the existing x86 candidate contract.
The lattice RA predicate uses program order and reads-from for happens-before
and ignores fence synchronization. Its plain catch-fire judgment concerns one
candidate. No equivalence between that judgment and whole-program race UB,
or between axiomatic RA and a timestamp machine, follows from the lattice edge.

## Check

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.AxiomaticBridge.Thms
```
