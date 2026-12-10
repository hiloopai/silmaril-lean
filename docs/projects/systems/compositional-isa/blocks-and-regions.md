# Blocks and regions

**Design proposal.** A block can stand for several instruction steps if we can
expand each of its outcomes into an execution with the same observations.
Replacing instruction execution by blocks also needs the converse. An incoming
branch to the middle of a block is a simple way for that converse to fail.

## From instruction names to paths

Write `Family Key Op := Key → Op` for a family of operations.

- An [instruction family][arch] maps each `InstId` (including operands) to
  a step `State → M State`.
- A proposed block family maps each `BlockId` to a checked path expansion,
  which defines an operation on admitted entry states. If state or exit
  types vary by key, use `Op : Key → Type` and `(k : Key) → Op k`.

For partial support, use `PMap Key Op` or restrict the key type to supported
keys, as in [`Arch.familyMap` and `Arch.restrict`][families]. An unsupported
key has no operation to dispatch. A supported step may block, fault or
exhibit undefined behavior (UB). Joining compatible families combines their
supported keys without specifying an execution order.

A **decoded occurrence** adds an image, an instruction start (PC), a decoded key and a
length. Two occurrences of the same key can have different successors.
[`CFrag`][control] returns a next address, but even its reified address
register does not select the next instruction. Supply a dispatch rule that
checks the current PC and a certificate relating each occurrence to the code.

Give a block a nonempty ordered path of occurrences, an entry and typed normal
exits. A port at label `ℓ` carries a state with `pc = ℓ` satisfying the
port's invariant. For multiple entries, index the allowed paths by entry.
Within a straight-line path, continue only on successful retirement to the
expected fallthrough PC and prove the next entry invariant. Normal fallthrough
may resume at the next instruction or an admitted suffix. Grouping instructions
into a block does not make the whole path atomic. Route other transfers to declared
exits or reject the block certificate. A fault or stop returns the
observations of the executed prefix and the terminal outcome, with only the
state information promised by the machine. Never run the remaining suffix.

A macro key therefore expands to a **path**. A [fragment arrow](architecture-category.md)
selects just one key per target instruction. [`Machine.Block.run_append`][block]
already composes total straight-line executions. For register-only paths, widen
the local steps to the union of their footprints and thread the state in order.
Sequencing effectful steps additionally needs a bind or a step relation with
explicit continuation and stop rules.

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
`Valid` requires an inhabited entry domain and soundness. `Exact` equates
the allowance with the reachable exits. Halts, stuckness and divergence have separate
judgments. An unknown target needs an upper bound such as `Targets.top`.

Scope the comparison to one image, admitted states, support, observation policy
and environment. Wire actual internal transfers to admitted entries and iterate
until first exit or a terminal outcome. The existing [`family_sound`][wiring]
uses local invariants and wiring to bound outward labels. Equality of whole
traces requires two further arguments.

1. **Expansion.** For each macro execution, exhibit an instruction path with
   matching entry, events in order and exit or terminal prefix. Concatenate
   witnesses at matching ports, cutting at the first region exit.
2. **Contraction.** For each admitted instruction execution to a boundary or
   terminal, partition it into such paths. Require coverage of reachable code,
   agreement on decoding, retirement and every possible failure, and no
   interior entry except an admitted split. Include a partial last path for
   an early stop. A macro must never skip a first exit followed by reentry.

Keep every interruptible boundary available to the environment. An event list
alone cannot let another thread change a later reply. Expose resumable cuts
with the intermediate state wherever interleaving is admitted, or prove the
environment cannot intervene there. See [memory and scheduling](memory.md).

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
or fairness. These categorical laws and the path comparison remain to be
formalized.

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
