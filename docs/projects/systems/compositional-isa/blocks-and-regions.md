# Blocks and regions

**Checked for finite and infinite executions of certified routed regions.**
For the same ISA, support and admitted input, `regions_split` equates
the behaviors of two source layouts, even with loops. It preserves finite
first exits and terminals, finite prefixes ending at a stuck instruction,
and the ordered visible word of each infinite internal run. The [test
ISAs][checks] exercise independent suffix entry, branching and loops.
The RV64 example below, hardware decoding and concurrent execution remain open.

## Checking a source family

Import [`Silmaril.Machine.Block.Paths.Thms`][laws]. The [definitions][paths]
use a common state `S` and a fixed image.

1. Supply `ISA.pc`, `label`, `advance`, `image` and `step`. The image maps
   concrete instruction starts to decoded keys and byte lengths. `dispatch`
   looks up the current PC. `step` receives the key, length and full state
   and relates them to a list of events and an outcome.
2. Give `src : BlockId → Source Label Inst`, using supported ids. For each
   admitted input `s` prove `M.Valid post (src b).code s`. At each reached
   occurrence this checks the label, decode and positive length. Every normal
   successor must satisfy the suffix certificate. At an internal cut its
   concrete PC must also equal `advance` applied to the old PC and length.
   At the last transfer, use `post` to constrain exit labels and state.
3. For `rs : RegionId → Region S Label BlockId`, prove `M.Closed src (rs id)`.
   At every admitted input the selected block must satisfy `Valid` and all
   its instruction starts must lie in support. Its normal final transfer
   must renew admission whenever the destination lies in support.
   `Closed` ignores `Region.rank`, so a constant rank suffices.
   The stronger `M.Wired src (rs id)` also requires strict descent at
   internal block transfers. `Wired.closed` forgets descent and
   `Wired.not_diverges` rules out infinite internal dispatch from admission.

The correspondence is `label (pc s) = ℓ`. A label can denote several
addresses. The certificate must hold at **each** admitted concrete state.
`valid_decoded` identifies the source occurrence at the actual PC. No inverse
address is chosen. Region support on addresses is the preimage of label
support. Refine the labels if two addresses must route differently or lie on
opposite sides of the boundary. Byte decoding, alignment, wrap and stability
of the supplied image are adapter obligations.

| Checked law | What it compares |
| --- | --- |
| `blocks_expand` | A list of block ids and the source flattened by `Machine.Block.compile`. This syntactic law alone says nothing about decoding. |
| `block_simulation`, `sequence_simulation`, `prefix_simulation` | Source and PC dispatch for the specified number of instructions, ending early on a terminal. A prefix can be observed even without a completed suffix. |
| `sequence_append`, `valid_cut`, `sequence_post` | Resumption at the actual intermediate state and the postcondition on normal completion. |
| `block_first`, `closed_composition`, `regions_closed_iff` | Finite first boundaries of instruction dispatch and, respectively, one exiting path or the routed block family. `region_composition` and `regions_iff` retain the ranked API. |
| `prefix_runs`, `regions_closed_runs`, `regions_runs` | A [`Machine.Trace.Runs`][runs] witness over instruction dispatch with the same events and tagged endpoint. This projection forgets the boundary restriction. |

`Op S E T` keeps `List E` with either `.ok s` or a tagged fault, stop or
unsupported outcome carrying `T`. In the lifted [first-exit system][region],
only normal outcomes have a label. Terminals lie outside support and have no
successors. A missing decode has no dispatch rule and cannot satisfy the
certificate at a reached occurrence. A decoded unsupported instruction can
report its own terminal. The laws imply neither progress nor inhabited entry
domains. They compare the same state and event types on both sides.

The first [test ISA][checks] uses two banks with the same abstract offsets. Two flips
followed by a branch exit at offset 3 or 4. Direct entry at offset 1 flips
the incoming bit once. Any terminal there retains events `[0, 1]` from entry
0 and skips the branch. Negative tests cover the wrong bank, a bad length,
a hidden exit before reentry and a nondecreasing rank under `Wired`.

In `LoopTest`, offset 0 emits `[7]` and enters the loop at 1. Group
offsets 1 and 2 together or split them into two blocks. `regroup`
proves equality of all three behaviors from 0. `silent` and `visible`
lift repeated traversals to dispatch runs with output `[7]` followed by
silence or an infinite repetition of `[1, 2]`, respectively. The latter
machine can also fault with `[7, 1, 2, 1, 3]`. Disabling the rule at 2
leaves a stuck prefix `[7, 1]` and excludes divergence from 0.

```sh
lake build --wfail +Silmaril.Machine.Block.Paths.Checks
lake env leanchecker --fresh Silmaril.Machine.Block.Paths.Checks
```

## From instruction names to paths

Write `Family Key Op := Key → Op` for a family of operations.

- An [instruction family][arch] maps each `InstId` (including operands) to
  a step `State → M State`.
- `ISA.blocks src` maps each `BlockId` to the operation of its nonempty
  source path. Certification is a separate premise. `ISA.regions src rs`
  restricts each operation to its region's admitted states.

For partial support, use `PMap Key Op` or restrict the key type to supported
keys, as in [`Arch.familyMap` and `Arch.restrict`][families]. An unsupported
key has no operation to dispatch. A supported step may block, fault or
exhibit undefined behavior (UB). Joining compatible families combines their
supported keys without specifying an execution order.

Two occurrences of the same key can have different successors.
[`CFrag`][control] returns a next address, but even its reified address
register does not select the next instruction. `ISA.dispatch` makes that
selection. For a block with several entries, give each admitted path its
own id. Grouping steps into a block does not make the path atomic.

A macro key therefore expands to a **path**. An [`ArchOver` arrow](architecture-category.md)
selects one key per target instruction. An adapter can use `toArch.sem` for
the register action and supply retirement, or use the correlated state and
address from `CFrag.sem`. [`Machine.Block.run_append`][block]
already composes total straight-line executions. For register-only paths, widen
the local steps to the union of their footprints and thread the state in order.
For finite effectful paths, `seq` supplies the continuation and stop rules.

## A split in RV64

Assume four-byte aligned, stable code with these uncompressed instructions
and no address wrap. Labels denote byte addresses.

```text
p      ADD  x5,x1,x2
p+4    ADDI x6,x5,1
p+8    BEQ  x6,x0,p+16
```

From `p`, the first step sets `x5 = x1 + x2`. The suffix sets `x6 = x5 + 1`
(both sums modulo 2⁶⁴) and exits at `p+16` if `x6 = 0`, otherwise at
`p+12`. Split at `p+4`. The path from `p` passes its updated state there.
An external jump to `p+4` must use the **incoming** `x5`, which need bear
no relation to `x1 + x2`. Admit that suffix independently or rule out the
jump. If fetch at `p+8` can fail in a weaker code contract, the first two
retirements still belong to the failure prefix.

The [RV64 fragment laws][rv] give the arithmetic steps and recover the
four-byte PC advance via `compute_step_eq`. The [extended machine][rv-ext]
supplies branch and fault semantics. The combined path and its split are
proposed tests, outside the checked architecture fragment.

## Which boundary does a run reach?

A block ends at its last transfer even if the target is inside its support.
Change the taken target above to `p` and one traversal ends back at the entry.
[`Semantics.Region.FirstExit`][region] instead follows steps until the first
normal transfer **outside** the support. For the looping input it may have
no result. A [region row][row] declares an allowance for normal exits.
`Semantics.Region.Valid` requires an inhabited entry domain and soundness. `Exact` equates
the allowance with the reachable exits. Halts, stuckness and divergence have separate
judgments. An unknown target needs an upper bound such as `Targets.top`.

Scope the comparison to one image, admitted states, support, observation policy
and environment. Wire actual internal transfers to admitted entries and iterate
until first exit or a terminal outcome. The existing [`family_sound`][wiring]
uses local invariants and wiring to bound outward labels. For certified
routing, `closed_composition` proves both directions by induction on
finite execution witnesses.

1. **Expansion.** For each macro execution, exhibit an instruction path with
   matching entry, events in order and exit or terminal prefix. Concatenate
   witnesses at matching ports, cutting at the first region exit.
2. **Contraction.** For each admitted instruction execution to a boundary or
   terminal, partition it into such paths. Require coverage of reachable code,
   agreement on decoding, retirement and every possible failure, and no
   interior entry except an admitted split. Include a partial last path for
   an early stop. A macro must never skip a first exit followed by reentry.

The path comparison uses the actual intermediate state without interference.
If an environment changes it, reestablish the suffix certificate on that
state. Keep every interruptible boundary available to the environment. An event list
alone cannot let another thread change a later reply. Expose resumable cuts
with the intermediate state wherever interleaving is admitted, or prove the
environment cannot intervene there. See [memory and scheduling](memory.md).

### Interface for a memory adapter

The path laws leave `E` arbitrary. For a single thread, use
[`FreeI I A`][free] with local terminal results in `A`. With a logging
handler, [`Supported.run`][run] returns the result and updated handler state
including the chronological log. Use [`Logged.Exchange I`][logged]
(`Sigma I.Reply`) as the event type.
Emit only the new suffix when the initial log is nonempty. Retain abort
replies and the observable handler state even on failure. `effects_append`
projects concatenated logs to the union of the selected effects.

For interleaving, [`Logged.Interleaving.Step`][logged] uses a handler
transition `H tid c s r s'` to advance just that thread
from `request c k` to `k r` and emits `(tid, ⟨c, r⟩)`. Compose such runs
with [`Runs.append`][runs] at the same shared state and **all** thread
continuations. The checked dispatch witnesses above have instruction steps.
A request-level comparison still needs a simulation preserving those finer
cuts, including prefixes of instructions that have yet to retire. Neither
instruction nor block atomicity follows from equality of completed logs.

### Stuck prefixes and infinite executions

For a fixed RegionId, `regions_cases` proves that at least one of the
following behaviors exists at each admitted input. Different choices
of a nondeterministic relation can realize several cases from the same
input. The two layouts in `regions_split` can have different block ids,
routes and admission domains. They must share support and both admit
the input being compared.

- `regions` records the first exit or tagged terminal with its events.
- `regionsBlocked` retains the log and the exact stuck state. By
  `inside_iff`, an internal dispatch prefix consists of complete
  internal blocks followed by a proper, possibly empty source prefix.
  `AtCut` exposes the next occurrence. By `regionsBlocked_iff`, no
  rule there means [`Stuck`][region] at that reachable state. A block
  with no completed outcome can still have emitted events before this
  cut. A pending request that another thread can enable requires the
  finer [memory semantics](memory.md).
- `regionsInfinite` records the visible word of **one** infinite internal
  execution. `regionsInfinite_iff` gives exactly the words of dispatch.
  The word is represented by all its finite list prefixes, including
  those ending within a step's log. These observation prefixes introduce
  no scheduling cuts.

A stuck state itself cannot diverge (`Execution.stuck_not_diverges`).
If no finite exit or terminal is possible **and** no internal prefix
reaches a stuck state, every reachable state has an internal successor.
Classical choice then supplies an infinite run. Absence of a first exit
alone does not imply divergence.

`Execution.Within` exposes the normal states and event lists of
[`Diverges`][region] via `Execution.diverges_iff`. Each index requires
an actual transition. `expand_infinite` joins finite instruction witnesses
at the shared full states of a given routed run. `contract_infinite`
partitions a given dispatch run by the source lengths at its reached
entries. `region_diverges_iff` gives the resulting equivalence for the
existing divergence judgment.

In both directions `Groups` starts the instruction cuts at zero and
advances by the selected source length. Every source has a head, so the
cuts are strictly increasing and cover arbitrarily late instruction indices.
No uniform length bound or nonempty event list is required. At each cut
the states agree and the next block emits the concatenation of the
instruction logs up to the next cut. `Groups.log` and `Groups.prefixes`
give cumulative and observable agreement.

| Behavior of a single infinite run | Checked characterization |
| --- | --- |
| `SilentAfter es` | The log reaches exactly `es` and all later steps emit `[]`. Equivalently, `es` is the greatest visible prefix (`Execution.silent_iff`). |
| `InfinitelyVisible` | Nonempty emissions occur arbitrarily late. Equivalently, cumulative event counts are unbounded (`Execution.visible_unbounded`). |

`Execution.visible_iff` makes these cases exhaustive and disjoint.
`Groups.silent_iff` and `Groups.visible_iff` preserve them in both
directions. Visibility here counts every element of `E` supplied by
the adapter. Divergence inside a single unfinished instruction is
outside this step relation. The results imply neither fairness nor
instruction or block atomicity.

### Other adapters

- **x86-64.** [`retire`][retire] advances RIP by the supplied length on
  success and propagates a fault. Check variable-length decoding separately.
  The [direct CFG certificate][cfg] excludes calls and returns.
  [`interleaving_sound`][x86] bounds first exits under a code-preserving
  contract with environment steps that leave the focused PC unchanged.
  Call resumption would need its own contract.
- **Maurer machines.** [Action words][maurer] already compose by concatenation
  and record one Boolean reply from the post-state of each action. Preserve
  the reply sequence even when two actions select the same operation. To branch
  on a reply, add a controller with a PC. A word's composite transformation
  need not be a named operation.

## Comparing blocks at a common interface

A proposed **locally posetal 2-category** makes the direction of a safety
claim explicit. Fix an event alphabet `E` and a common terminal type `T`
including any observable terminal state.

- Objects are boundary interfaces, represented by the disjoint union of their
  typed ports.
- A 1-cell from `X` to `Y` is a relation `X → List E → (Y ⊕ T) → Prop`.
  Identity returns the input with an empty trace. Compose in execution order
  by matching normal states and concatenating traces. A terminal on the left
  passes through unchanged.
- A 2-cell `P ⇒ Q` between parallel arrows means pointwise inclusion
  `P ⊆ Q`. Vertical composition is transitivity. Horizontal composition
  follows from monotonicity in both arguments.

Trace concatenation and terminal short-circuiting give associativity and the
unit laws. Interchange holds because there is at most one 2-cell between
any two parallel arrows. For total input and output abstractions `a` and `b`,
viewed as empty-trace arrows, the concrete-to-abstract lax square is

```text
concrete ≫ b  ⊆  a ≫ abstract
```

Every projected concrete behavior must be allowed by the abstract model.
For identical ports, contraction gives this inclusion with instructions on
the left and macros on the right. Expansion gives the reverse. Equality of
finite boundary behaviors alone says nothing about progress, infinite runs
or fairness. For one common state type, `idle_seq`, `seq_idle`, `seq_assoc`
and `seq_mono` are checked. The heterogeneous 2-category and lax squares
for changes of state or observation are still a proposal.

[paths]: ../../../../Silmaril/Machine/Block/Paths/Defs.lean
[laws]: ../../../../Silmaril/Machine/Block/Paths/Thms.lean
[checks]: ../../../../Silmaril/Machine/Block/Paths/Checks.lean
[runs]: ../../../../Silmaril/Machine/Trace.lean
[logged]: ../../../../Silmaril/Machine/MemInterface/Logged/Defs.lean
[free]: ../../../../Silmaril/Machine/MemInterface/V2/Free/Defs.lean
[run]: ../../../../Silmaril/Machine/MemInterface/Supported/Defs.lean
[arch]: arch-fragments.md#the-generic-api
[families]: ../../../../Silmaril/Machine/ArchFragment/Arch/Defs.lean
[control]: ../../../../Silmaril/Machine/RegisterFragment/Control/Defs.lean
[block]: ../../../../Silmaril/Machine/Block.lean
[rv]: ../../../../Silmaril/Machine/ArchFragment/RiscV/Thms.lean
[rv-ext]: ../../../../Silmaril/Machine/RiscV/Ext/Machine/Defs.lean
[region]: ../../../../Silmaril/Semantics/Region/Semantic/Defs.lean
[row]: ../../../../Silmaril/Semantics/Region/Defs.lean
[wiring]: ../../../../Silmaril/Semantics/Region/Semantic/Thms.lean
[retire]: ../../../../Silmaril/Machine/ArchFragment/X86/Defs.lean
[cfg]: ../../../../Silmaril/Machine/Region/X86/CFG/Defs.lean
[x86]: ../../../../Silmaril/Machine/Region/X86/CFG/Semantic/Thms.lean
[maurer]: ../../../maurer-machines.md#execution-and-categories
