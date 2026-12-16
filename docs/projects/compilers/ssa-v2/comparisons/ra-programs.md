# RA-F · Program agreement and private initialization

**[Neel Krishnaswami][notice]** posed the history-compression question in
*ssa-v2*, `notes/concurrent/ra/proofs.md` (RA-F), at
[`b38772309c535fd1b8fd0c80639f50b3617641aa`][b387]. The original pin is
`80df7eaef18731316a51ccf036a32b6eb662b033`. His [standard calculus][dec16]
supplies the typed regions, [scheduler][sched], [program][prog] and CSL derivation.
The archive semantics, program comparison and delayed initializer are new
Silmaril work extending the [finite-schedule proof][finite].

**Result.** With private initialization, every closed standard SSA region
has the same reachable-fault verdict, possible divergence and observable
returns in compact RAV and in the full non-atomic history model. Excluding
early reads alone does **not** justify moving an initializer across a fork.

## What agrees

[`SSA.RAF.Program.Agree p q`][defs] compares compact `p` with archive `q`
from one main thread, zero views and empty memory. `region_agrees r` uses
the same tree on both sides, `Tree.forget (r.den PUnit.unit)`. It needs
neither a safety premise nor a CSL proof. `program_agrees` also applies to
trees of the plain heap signature.

| Observation | Meaning and [public theorem][thms] |
|---|---|
| Fault and safety | `faults_iff` matches existence of a finite prefix of successful steps after which **some** thread can fault. `safe_iff` rules this out at **every** reachable state, including entry. Another thread may still be able to step. |
| Return | `returns_iff` tests whether **some** run reaches `St.Done` with a result and erased heap satisfying a given predicate invariant under simultaneous permutation of names. The predicate may test data and aliasing. Other runs may fault. |
| Divergence | `diverges_iff` matches the scheduler’s greatest-fixed-point convention, a bottom thread or a step into another such state. There is no fairness restriction. |
| Aggregated outcome | `outR_none_iff` says that any reachable fault makes the outer `outR` equal to `none`. For `some O`, `outR_observations` characterizes the inner `none` (divergence) and successful nominal result classes tested by the same return predicates. |

The proof follows actual `RAV.RPoolStep` continuations. The reference uses
`RAF.FullStep` for ordinary memory, keeps both coin-flip results and runs
logical checks on the projected heap. It reuses SSA’s thread and lock rules.
`Related` matches memory. `Paired` matches all main, child and lock views
under the [clock translation][finite]. `fault_here`, `compress_step` and
`expand_step` prove the correspondence at each action boundary.

**Names.** The archive keeps deletion markers and reserves every binder and
the support of past control states. Exact expansion requires the compact
step’s new names to avoid this finite reserve. `Initialization.reserved_name`
shows why, even from related empty memories. With an infinite name type and
decidable equality, `freshen` permutes a compact successor while fixing
the current configuration. Thus agreement covers unrestricted RAV runs.
Only the archive enforces global freshness. `return_of_archive` preserves
literal results and erased heaps in the reverse direction.

## Why the first write matters

In the main theorem each allocation hides two consecutive messages, an
allocation marker and the initial data. The [split model][split] exposes
one marker at program entry, with arbitrary fresh address and positive
clock. The continuation is a typed region with that address free.
`NoEarlyRead` excludes even a read request on **every** successful prefix
before the first data write. `SplitMay r Q` asks whether a prefix and a
successful first write can reach a state satisfying `Q`. With `Q = Faults`
this counts only faults *after* initialization.

| Typed program | [Evidence in `SSA.RAF.Program.Initialization`][init] |
|---|---|
| Marker, sole thread writes a numeral, then any typed continuation | `eager_fold` matches the exact successor and reserve of one initialized allocation. `eager_faults_iff`, `eager_returns_iff` and `eager_diverges_iff` connect the explicit write to compact RAV. |
| Initialize 0, fork a child that writes 1, join, read, free, return | `folded_joined` identifies Krishnaswami’s `Std.prog1D16`. `hidden_safe`, `hidden_returns`, `hidden_result` and `archive_hidden` prove absence of faults and divergence, existence of an exit and result 1 at every exit. |
| Fork between the marker and the parent’s write of 0 | `exposure_distinguishes` proves both split programs satisfy `NoEarlyRead`, but only the delayed one can fault after initialization. In `delayed_race` the parent writes first. The child inherited the marker clock and tries to write 1 to the live cell containing 0. |

This counterexample concerns folding an **exposed** initialization interval.
It leaves the private translation intact. The general split-write theorem
is for an initial numeric write in an otherwise empty pool. The main
program theorem allows arbitrary SSA initial values with the pair hidden
at every allocation.

## Scope and import

The memory comparison specializes [Kaiser et al., *Strong Logic for Weak
Memory*][paper], ECOOP 2017, Fig. 2 and p. 17:25. Faults combine invalid
accesses, the non-atomic race tests and SSA control or logical failures.
There is no equivalence claim for Iris, atomics, arbitrary λRN programs or
external lock semantics. The observation omits raw histories, binder sets,
deadlock and fairness. The split example uses typed SSA continuations
without requiring the delayed program to have an ownership derivation.

```lean
import Silmaril.SSA.RAPrograms.Initialization.Thms

open SSA SSA.RAF.Program SSA.RAF.Program.Initialization

example {T : Std.sigD16.Ty} (r : Ref.CTmD16 (Std.thrD16 ℕ) [] (.arr T) .reg) :
    RAV.RPoolFaults (RAV.overT ℕ).MR (start (region r)) .empty ↔
      Faults ∅ (start (region r)) (fun _ => .empty) :=
  (region_agrees r).faults

example : SplitMay (delayed (A := ℕ)) Faults ∧ ¬SplitMay (eager 0 (joined (A := ℕ))) Faults :=
  (exposure_distinguishes ℕ).2.2
```

Build the [clients][tests] with `lake --wfail build +Silmaril.SSA.RAPrograms.Tests`.
For the main theorem alone import `Silmaril.SSA.RAPrograms.Thms`.
Use `#print axioms SSA.RAF.Program.region_agrees` to inspect its dependencies.

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[b387]: ../../../ssa-krishnaswami-b387.md
[dec16]: ../../../ssa-krishnaswami-dec16.md
[finite]: ra-f.md
[sched]: ../../../../../Silmaril/SSA/KrishnaswamiDec16/RA/Sched/Defs.lean
[prog]: ../../../../../Silmaril/SSA/KrishnaswamiDec16/Std/Example/Thms.lean
[defs]: ../../../../../Silmaril/SSA/RAPrograms/Defs.lean
[thms]: ../../../../../Silmaril/SSA/RAPrograms/Thms.lean
[split]: ../../../../../Silmaril/SSA/RAPrograms/Initialization/Defs.lean
[init]: ../../../../../Silmaril/SSA/RAPrograms/Initialization/Thms.lean
[tests]: ../../../../../Silmaril/SSA/RAPrograms/Tests.lean
[paper]: https://doi.org/10.4230/LIPIcs.ECOOP.2017.17
