# Interchange for Silmaril's TSO and release/acquire models

Staging is a one-way inclusion for finite labelled TSO executions. The
reverse fails even when both schedules have the same drained final memory,
because a read can observe a different byte. For axiomatic release/acquire
(RA), adding phase edges to happens-before gives a separate one-way inclusion on
the same candidates and final observations. Two releases to the same byte
show that this inclusion can also be strict. The following sections give the
carriers and stage boundaries for these claims. [Lean laws][laws] · [Checked witnesses][checks]

## Model and observation interfaces

| Interface | Execution or behavior | Observation and order |
| --- | --- | --- |
| Word FIFO TSO | `Tso.Step`, `Flush`, `WeakStep` and `Execution` over abstract addresses and values | `Event.load` carries the returned value. A path fixes its starting and ending heap-plus-buffers. `Concurrent` existentially forgets the ending state. |
| Byte FIFO TSO | `XState`, `XStep`, `XFlushes`, `XWeakStep` | An event records its thread, address and bytes, including load and locked RMW returns. `XWeakStep` hides finite flushes before and after the event. A flush moves a whole FIFO entry. |
| Axiomatic TSO and RA | `Exec` is a finite list of access units with per-byte `rf`, `co` and locked pairs. `Exec.Tso` and `Exec.Ra` are predicates on these candidates. | `Lattice.Model.Le M N` means every candidate allowed by `M` is allowed by `N`. The observational order on reachable final states is inclusion for a fixed test and trace set. |
| Litmus and CIR | `Litmus.OpReach` executes selected traces and drains buffers. `Litmus.AxReach` selects one trace per thread and requires well-formed candidate units, matching read bytes and model consistency. `Cir.Prog.BehavIn` uses `AxReach` over a fixed value domain. `Behav` existentially quantifies that domain. | `Final` holds registers and memory. `Test.outcome` projects the keys named by a condition. Equality of such outcome sets can identify executions with different internal graphs, schedules or unselected final state. `Cir.safe_anti` transfers universal safety in the reverse direction of inclusion. |
| Process TSO | `Process.Mt.tso` supplies a `MemSys` to the scheduler `MtStep`; the process state includes threads, primitives and mapped memory. | `ByteView.view_projects` matches a thread's byte view and `silent_path_projects` maps finite silent process paths to FIFO flushes, preserving mapping regions. These projections concern memory views and propagation. |

[TSO definitions][tso] · [Axiomatic definitions][axiomatic] · [RA and model inclusion][lattice] ·
[Litmus observations][litmus] · [CIR behaviors][cir] · [CIR safety][cir-laws] · [Process TSO][process] · [Byte projection][byte-view]

The lattice's RA is the all-release/all-acquire access fragment. It uses
locked atomicity, acyclic per-location coherence, acyclic
`hb = (po ∪ rf)⁺`, and irreflexivity of `hb ; com` with
`com = rf ∪ co ∪ fr`. Fences supply no RA synchronization edges.
`Cir.Mode` records the source intent and CIR lowering leaves model selection
to `BehavIn` or `Behav`. Track A's mixed SC profile also uses the phrase
release/acquire for race classification over an SC history. Its state and
observations are those of the SC classifier. [RA definition][lattice-defs] ·
[CIR lowering][cir] · [Track A profile][track-a]

`Lattice.Model.Le M N` means `M ⊆ N`, so a model refines another
when it admits fewer behaviors. In this orientation `Lattice.tso_le_ra`
states that axiomatic TSO refines RA on all candidates. The reverse fails on the
well-formed IRIW candidate (`iriw_wf`, `sep_tso_ra`), and the lattice also
separates the models with `sep_tso_ra_w22`. Universal safety therefore
transfers from RA to TSO.
`axReach_tso_ra` lifts the forward comparison to the same `Final` at fixed
`t` and `T`. Outcome projections preserve that direction, and
`Cir.behavIn_mono` and `Cir.behav_mono` lift candidate inclusion to CIR.
The combined `run_explains_ra_paired` adapter preserves the recorded reads,
final memory and locked pairs of an `OpAx.Run` with `ThreadsOk` and
`ThreadCells`. The existing operational/axiomatic TSO equivalence
`OpAx.op_iff_ax` uses drained final buffers, per-thread cells, well-sized
RMWs, initialized footprints and paired locked halves as specified in its
statement. `OpAx.partialForward_not_explained` shows why cell shape
matters in the operational-to-axiomatic direction. Separately,
`TsoVerdicts.op_eq_ax` is equality of projected outcomes under a
successful per-test certificate. [Lattice theorems][lattice] ·
[Litmus theorems][litmus-laws] · [TSO correspondence][opax] · [Lean adapters][laws]

## Finite FIFO schedules

Fix a labelled step relation, two lane traces per phase, and an initial
machine state. For TSO use `XWeakStep` (bytes) or `WeakStep` (words),
thread-labelled fragments in local program order and disjoint lane thread
identities when interpreting the lists as two threads. The schedule lemma
itself is generic in labels and step and needs no identity or address
disjointness. Its sequencer threads the whole intermediate state.

```text
(P₁ ∥ Q₁) ; (P₂ ∥ Q₂) ⊆ (P₁ ; P₂) ∥ (Q₁ ; Q₂)
```

Here `;` on one lane is list append, `∥` ranges over the repository's
order-preserving shuffles, and `;` between stages is composition through a
common intermediate state. `exists_interleaved_iff_concurrent` recovers `Concurrent` by hiding the
final state of `Interleaved`. `Staged` composes two such relations. The theorem
`staged_interleaved` concatenates the two shuffles and the corresponding
finite paths. It retains the exact final state, including all buffers,
so endpoint projection preserves the inclusion. The stage cut orders
visible issue and passes pending stores through; a flush can occur before
or after any visible step permitted by `XWeakStep`. An extra requirement
that buffers are drained at the cut would give a smaller staged relation.

`Execution.append` supplies path sequencing, and `execution_append_iff`
recovers the exact intermediate state from any concatenated path.
`Execution.nil` is the identity path at a fixed state. The empty trace is also the shuffle unit
(`interleaved_nil_left`, `interleaved_nil_right`). With both lanes empty,
this choice permits exactly stasis. A propagation-only path belongs to
`XFlushes`; admitting it as an empty observation would require a different
endpoint relation. In a complete litmus run the global drain is an
additional completion condition, independent of the empty-list equations.
The parallel operation here composes the labelled lane traces. Projecting
each branch to just its closed input/output relation loses the schedule
needed to run it with the other branch. [TSO definitions][tso] ·
[Litmus operational reach][litmus] · [Lean laws][laws]

For `tso_read_zero_strict` take initially mapped zero memory and empty
buffers. Thread 0 atomically exchanges byte 0 from 0 to 1 in stage 1;
thread 1 reads byte 0 in stage 2. The independent lanes can read 0
before the exchange. In the staged run the exchange updates memory
directly and there is no buffered store to flush. The later read
therefore cannot return 0. `tso_staged_read_one` checks the staged
outcome reading 1. Both positive executions end with byte 0 equal to
1 and empty buffers. Erasing the read result and comparing only final
memory would lose this particular distinction. [Checked witnesses][checks]

## RA candidates with a phase order

The repository's RA interface checks a complete execution graph. CIR has
local `Stmt.seq`, `Stmt.skip` and a list of threads whose traces are
collected together over one initial memory. Its sequential replay lemmas
concern a one-thread fragment and carry hypotheses on model bounds and
program shape. `Exec` and `Model` supply no RA sequencing or parallel
product on open behaviors, no RA semantic composition unit, and no
operation that glues separately judged candidates at a cut. In particular,
a global candidate chooses cross-thread `rf` and one `co` order per
byte. Separate final outcomes do not carry these choices.
`BRel.seq` composes edges inside a candidate, while `Model.inf` and
`Model.sup` combine consistency predicates by intersection and union.
[CIR thread execution][cir] · [Sequential CIR theorems][cir-seq] ·
[Axiomatic relations][axiomatic] · [Model operations][lattice-defs]

`RaStaged phase` is one explicit phase restriction of the existing RA
predicate. The caller supplies `phase : Ev → Nat` and assigns all units
of a split access or grouped locked instruction the same phase. Over a
fixed candidate with the same `po`, `rf`, `co`, `fr`, and locked
pairs, the restriction adds an edge from every earlier-phase unit to
every later-phase unit. It checks RA with the transitive closure of this
augmented `po ∪ rf` for the acyclicity and `hb ; com` clauses.
`raStaged_le_ra` erases those constraints and `axReach_raStaged_ra`
lifts this erasure through the same test, trace set and final projection.
`raStaged_iff_of_hb` restores equality when all added edges already
follow from the original `hb`. A constant phase is the special case
with no added edges. [Definitions][defs] · [Lean laws][laws]

`ra_final_byte_strict` uses a CIR program with two one-byte releases to
the same initial zero byte. Thread 0 writes 1 and thread 1 writes 2, with
one fixed trace per thread and phases 0 and 1 respectively. Independent
RA allows coherence order `[thread 1, thread 0]`, hence final byte 1.
Phase order forces a happens-before edge from thread 0 to thread 1.
The reverse coherence edge would violate irreflexivity of augmented
`hb ; com`. The test checks that every staged final state ends in 2
and `ra_staged_some` checks a staged witness. The proof uses the
repository's completeness theorem `Litmus.candidates_complete` to
cover every well-formed candidate of these CIR traces. The test uses the stated phase predicate on the original CIR program. [Checked witnesses][checks] ·
[Candidate completeness][litmus-laws]

## Structural interchange and lax composition

Structural interchange has source and target built from two monoidal
products on objects.

```text
χ : (A ⊗ B) ⋆ (C ⊗ D) → (A ⋆ C) ⊗ (B ⋆ D)
```

For the finite trace-language poset, objects are sets of words, `⊗` is
shuffle, and `⋆` is concatenation. The order on objects is behavior
inclusion. The inclusion of the displayed source language in the target
language is the component `χ` in this thin category. The schedule
argument behind `staged_interleaved` supplies the inclusion direction at
the word level. The language comparison quantifies over choices of words
in the four language objects. Its monoidal and coherence argument is
given for the language poset in the ordered Freyd guide. This assessment
establishes no structural `χ` on the repository's FIFO endpoint
observations or axiomatic memory models. [Finite trace-language interchange][freyd-trace] · [Lean schedule theorem][laws]

Lax parallel composition uses the order in a single hom-set.
For `f : X → Y`, `h : Y → Z`, `g : U → V`, and `k : V → W`,
the comparison for a parallel arrow operation `P` is

```text
P(f,g) ; P(h,k) ≤ P(f ; h, g ; k)
```

Both sides have boundary `X ⊗ U → Z ⊗ W`. The FIFO theorem supports the
corresponding inclusion of endpoint relations at one fixed machine-state
boundary `S → S`, indexed by the four supplied lane traces. It keeps the
labels available when forming each parallel composite. The theorem gives
no operation `P` on arbitrary relations `S → S` or on typed computation
arrows. The RA phase adapter gives model and observation inclusion,
`RaStaged phase ⊆ Exec.Ra` and its lifting to the same `Final`. Its domain
has one candidate graph and one phase assignment, with neither a
structural interchange operation nor a parallel arrow operation.
[Ordered Freyd composition contract][freyd] · [Lean interfaces][laws]

## Reuse boundary

| Desired interface | Available result |
| --- | --- |
| Directed interchange of finite visible FIFO schedules | `staged_interleaved`, with exact endpoint preservation and strictness at a read observation. |
| A phase comparison using axiomatic RA | `RaStaged` and erasure on the same graph or its litmus final states. Equality holds for already-ordered phases, and strictness is checked for a shared-byte final observation. |
| Safety transfer across models | `Model.Le`, `axReach_mono`, CIR monotonicity and the operational explanation adapter under its shape hypotheses. Under `Unsplit` and `Drf`, `Lattice.drf_sc_ra` also gives an SC consistency reduction for each RA candidate. |
| Duoidal or ordered Freyd model on memory computations | Requires a choice of open behavior carrier, well-defined products on the chosen observation equivalence, units, monotonicity and coherence. The finite schedule and graph comparisons supply directed laws at their stated interfaces. The existing TSO and RA model APIs leave that categorical interface unspecified. |

[Lean laws][laws] · [Ordered Freyd contract][freyd] · [Landed finite iteration][iteration] ·
[Landed SC interpretation][sc-interpretation] · [Landed categorical evaluator][evaluator]

## Reproduce

Run these commands from the repository root with its pinned Lean and Lake dependencies.

```sh
lake build --wfail +Silmaril.X86.MemoryModel.Interchange.Thms +Silmaril.X86.MemoryModel.Tso.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/x86/memory-model/Interchange.lean
make check CHECK_TARGETS='+Silmaril.X86.MemoryModel.Interchange.Thms +Silmaril.X86.MemoryModel.Tso.Thms'
git diff --check
```

The witness file also prints transitive axiom dependencies for the new
definitions, exported laws and checked examples. The allowed set is
`propext`, `Classical.choice` and `Quot.sound`. [Policy][policy]

[defs]: ../../../Silmaril/X86/MemoryModel/Interchange/Defs.lean
[laws]: ../../../Silmaril/X86/MemoryModel/Interchange/Thms.lean
[checks]: ../../../tests/x86/memory-model/Interchange.lean
[tso]: ../../../Silmaril/X86/MemoryModel/Tso/Defs.lean
[axiomatic]: ../../../Silmaril/X86/MemoryModel/Axiomatic/Defs.lean
[lattice-defs]: ../../../Silmaril/X86/MemoryModel/Lattice/Defs.lean
[lattice]: ../../../Silmaril/X86/MemoryModel/Lattice/Thms.lean
[litmus]: ../../../Silmaril/X86/MemoryModel/Litmus/Models/Defs.lean
[litmus-laws]: ../../../Silmaril/X86/MemoryModel/Litmus/Models/Thms.lean
[opax]: ../../../Silmaril/X86/MemoryModel/OpAx/Thms.lean
[cir]: ../../../Silmaril/X86/Concurrency/Cir/Defs.lean
[cir-laws]: ../../../Silmaril/X86/Concurrency/Cir/Thms.lean
[cir-seq]: ../../../Silmaril/X86/Concurrency/Cir/Seq/Thms.lean
[process]: ../../../Silmaril/Process/Mt/Defs.lean
[byte-view]: ../../../Silmaril/Process/Mt/Tso/ByteView/Thms.lean
[track-a]: ../databases/track-a-concurrency.md
[freyd]: letpariter-ordered-freyd.md
[freyd-trace]: letpariter-ordered-freyd.md#trace-model-and-evidence
[iteration]: sc-brookes-iteration.md
[sc-interpretation]: brookes-letpariter.md
[evaluator]: letpariter.md
[policy]: ../../../policy.toml
