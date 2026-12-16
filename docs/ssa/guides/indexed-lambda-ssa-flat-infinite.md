# Infinite paths and unreachable padding in flat λSSA

**Neel Krishnaswami** wrote *λ_SSA, ordinary SSA, and the label calculus*
(`notes/ssa.md`, §§1–2, revision `80df7eaef18731316a51ccf036a32b6eb662b033`).
See the [source notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The λSSA calculus follows **Jad Ghalayini and Neel Krishnaswami**,
[*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2).
See also [Ghalayini’s thesis notice](../../../NOTICES/imbrem-thesis/README.md).
The transfer rules, extension by extra blocks, event recording and proofs
here are new Silmaril work. The pinned development is unchanged.

## What padding preserves

An [indexed flat table](indexed-lambda-ssa-flat.md) stores an entry,
internal blocks and exits. A switch with no arms lowers to a jump whose
operand aborts. When there are **no blocks and no exits**, binary syntax
still needs a label. The translation supplies one private self-loop.
Could this loop turn stuck code into a divergent computation?

**No execution from the entry reaches the loop.** The abort operand
cannot finish the jump. It can still evaluate a prefix of the scrutinee
and reach a divergent primitive. More generally, adding any number of
unreachable blocks preserves and reflects each infinite path, with exactly
the same block numbers, payloads and machine states at every jump.

Import [`Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Thms`](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Infinite/Thms.lean).
The following names are relative to `Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite`.

| Question | Public result |
| --- | --- |
| Can a transfer enter an inserted block? | `Padding.transfer_iff`, `Padding.reach_iff`, `Padding.inBounds` |
| Does a specific infinite path survive in both directions? | `Padding.path_iff`, `Padding.observed_path_iff` |
| Does finite evaluation still return the same exit, value and state? | `Padding.eval_iff` |
| Is there an infinite execution of internal transfers? | `native_internal_iff`, `Padding.internal_iff` |
| Can a primitive diverge after finitely many transfers? | `Padding.reached_primitive_iff`, `Padding.external_iff` |
| What happens with no labels? | `pad_no_internal`, `pad_external_iff`, `empty_switch_iff` |
| Which event histories can a path produce? | `Padding.record_iff`, `Padding.history_iff`, `Padding.invocation_iff` |

[Padding](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Infinite/Padding.lean)
requires only a **syntactic** correspondence. For old and new block counts
`b ≤ B`, `relocate` keeps block `i < b` at `i` and moves exit `b + j`
to `B + j`. The native entry and first `b` blocks must be expansions
under this map. The other blocks are arbitrary. The target used by abort
may even be one of those blocks. There is no semantic side condition
about reachability, typing, totality or determinism.

Use `Padding.expand g target` for an existing label, `Padding.pad g`
for the label-free graph or `Padding.appendBlocks g target extra`
for an arbitrary suffix. For an actual typed `Flat.Entry.Table` use
[`Table.padding`, `Table.path_iff`, `Table.internal_iff` or `Table.external_iff`](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Infinite/Table.lean).
These apply before packing, with arbitrary captured environments.

## A silent infinite path

This graph has one block and no exits. The native table adds a second
block and chooses it as the abort target. The constant payload and state
on the first block describe genuine transfers even though there are no
primitive effects.

```lean
module

import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Thms

open Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA
open Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite

private def spin : FiniteCFG .indexed Nat 1 0 1 :=
  ⟨.br 0 (.bv 0), fun _ => .br 0 (.bv 0)⟩

private def extra : Fin 1 → LambdaSSA.Flat Nat 2 2 := fun _ => .br 1 (.bv 0)

private def points : Nat → Point Unit Nat
  | 0 => .entry
  | _ + 1 => .block 0 .unit 5

example (instr : Nat → Value Unit → Nat → Value Unit → Nat → Prop) :
    IsPath (NativeTransfer instr (fun _ => .unit) (appendBlocks spin 1 extra) 5) points := by
  apply ((Padding.appendBlocks spin 1 extra).path_iff points).mpr
  exact ⟨rfl, fun
    | 0 => ⟨by decide, .br .var⟩
    | _ + 1 => ⟨by decide, by decide, .br .var⟩⟩
```

## Why absence of a return is insufficient

A [path](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Infinite/Defs.lean)
starts at `Point.entry`. Each successor requires a successful `Flat.Step`
to an internal label. Each block receives the original captures extended
by the latest payload. An exit, a missing transition or a failed
elimination cannot supply a successor. There is no rule for waiting at a
point without executing a jump.

[The native characterization](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Infinite/Native.lean)
unfolds Isotope’s greatest fixed point. In a finite flat tree internal
divergence is impossible. A divergent graph either reaches local
primitive divergence or can continue by another successful transfer
to a divergent configuration. In the latter case, when no divergent
primitive is reachable, classical choice builds a **single** infinite
stream. The converse uses coinduction on the stream or folds back along
the finite prefix. Arbitrarily long finite prefixes alone are never used
to infer an infinite path.

`RunsForever` and `ReachesPrimitive` are existential. The relation
`instr` specifies successful finite transitions. The independent predicate
`prim` specifies which calls can diverge at a given argument and state.
An instruction can have neither behavior, or both. Under deterministic
`instr`, `eval_not_forever` shows that a successful return rules out
infinite transfers. It places no constraint on `prim`.

```lean
module

import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Thms

open Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA
open Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite

example (g : FiniteCFG .mixed Nat 0 0 1)
    (instr : Nat → Value Unit → Nat → Value Unit → Nat → Prop)
    (prim : Nat → Value Unit → Nat → Prop) (env : LambdaSSA.Semantics.Env Unit) (s : Nat) :
    ¬ LambdaSSA.Semantics.Diverges instr (.region env g.pad.erase s) ∧
    (LambdaSSA.Semantics.External.Diverges instr prim (.region env g.pad.erase s) ↔
      LocalDivergence instr prim env g.entry s) :=
  ⟨pad_no_internal g, pad_external_iff g⟩
```

## Effects and observation limits

[`record instr emit`](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Infinite/Effects/Defs.lean)
appends a finite list of events per successful instruction. Choose
`[]` for a silent transition, even one that changes state. The log
starts empty. `history_prefix` proves that later histories extend earlier
ones. Every path admits a recording, and forgetting the log recovers
the original path. For a fixed path, `Padding.history_iff` compares
all possible histories at every transfer. This includes permanently empty
or eventually constant histories and histories of unbounded length.

`Padding.invocation_iff` tests an opcode, its argument, state and log
immediately **before** a call, even if the current block never jumps.
Only already completed effects are in that log. The [local proof](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Infinite/Local.lean)
follows successful prefixes and selected arms, including the temporary
binders of larger switches. Abort preserves divergent scrutinee prefixes.
The indexed jump and local tree rules operate on the written branches.
At the operand level, both `Operand.Eval` and `OperandDiverges` reuse
the native expression rules on the existing binary expansion.

The results concern executions from the original entry. Starting in
an inserted block can yield arbitrary behavior. There is no fairness
or universal termination claim. The primitive predicate carries no trace
of the inside of a divergent call. Transfer counts exclude administrative
expression reductions. For a typed native graph with no captures,
[`Padding.packed_internal_iff` and `Padding.packed_external_iff`](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Infinite/Packed.lean)
transport existence of divergence through the existing packed execution
theorem. Pointwise path comparison ends before packing. There is no new
adequacy claim for weak interaction-tree order or for
[selected nested regions](../../../Silmaril/SSA/IndexedLambdaSSA/Tiers/Regions/Relational/README.md).

## Reproduce the checks

The [public clients](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Infinite/Checks.lean)
cover an eventually silent backedge, two ordered effects per iteration
through the last of three arms, a divergent empty scrutinee, a unary arm,
a missing response, an unreachable self-loop and a nondeterministic
binary choice between a shifted exit and an infinite path.

```sh
root=Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite
make check CHECK_TARGETS="+$root.Thms +$root.Checks"
lake env leanchecker --fresh "$root.Thms"
lake env leanchecker --fresh "$root.Checks"
```
