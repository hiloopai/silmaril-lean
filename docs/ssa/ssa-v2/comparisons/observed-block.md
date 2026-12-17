# Base S2 · Moving a block outside a fresh allocation

**A fresh-only guard can forget the key of an isolated cell.**
When the observation passes its witness to a lambda defined in the
original context, the proof can move that block outside the instruction.
This proves the [shifted region equation][test] for the block classes
below. [Inlining the free](inline-independence.md) gives a
counterexample to unrestricted S2.

[Neel Krishnaswami][notice] wrote *ssa-v2*, including the language,
rules and soundness proofs. See revision
`80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/lab-assertions.md` §§4.10, 6.1 (S2, S7),
`notes/lab-assertions-theory.md` §§1.3, 1.8 and
`lean/SSA/Ref/{Replace,Sound}.lean`. The extraction and comparison
proofs are new. They use all 123 [base rules][rules], the five
[standard contracts][specs], an empty equation table,
`HeapTypicality.effects` and infinite decidable names.

## Which programs qualify?

In [`SSA.BasePreservation.ObservedBlock`][api],
[`receive f v H`][defs] runs an action, observes `H` and jumps with
the witness. The original producer is `(receive f v H).ssubst (.lam b)`.
The action reply is in scope in `H`. The block sees the old parameters
and the observation witness, which can itself carry the reply.
The comparison keeps the original code on the left.

| Result | Sufficient premises and conclusion |
| --- | --- |
| [`continuation`, `relay`][obs] | From a typing of any observation on heaps supported by the environment, recover its continuation at the **same grade and mode** on `reached H R`. This keeps the input heap in `R` and requires a part offering the witness. Conversely, a functional observation enabled on `R` can return to this interface with all three flags. |
| [`extract`][proof] | Given the original typing on supported input heaps, derive the typing of `.slet (.lam b) (receive f v H)` and the equation. Keep the exit, mode and grade. Any block and any of the five instructions qualify. |
| `isolated` | For a [producer][producer] with exact input and unique output per private witness, give the [trial][trial], isolation at every enabled input and [`AllocationKeys.Check false`][keys] on **the block alone**. Obtain `Proven (ProducerTest.fresh p)`. |
| `fresh`, `equation` | The same key check works whenever the witness is allocated. Alternatively, [`ProtectedNames.Relayed true`][relay] on the block works for any output. `equation` accepts any substitution and an ordinary total typing there at any grade. [`ProducerTest.call`][producer] adds a frame and any separately typed caller. |

## Why the proof crosses the guard

1. At an enabled observation, typing forces global functionality.
   On the **actual** supported heap this bounds the witness by the
   names in scope. Add a variable for it by [support-preserving
   substitution][support] and eliminate the observation there.
   Other footprints offered for that witness may have arbitrary keys.
2. Type the observation with a direct jump. Read-only invariance now
   preserves the entire input heap. At the instruction, the contract
   fixes the action footprint per reply and the owned frame uses names
   in scope. Hide the reply existentially in the block's entry.
3. Reuse `opFresh` where needed, compare by **stoup β at the root**
   and recover effects even under active invariance. Only the extracted
   program needs a stronger fresh exit. Replacement and transitivity
   give the equation on adding one fresh parameter, at unrestricted return.

## Live client

[The program][example] starts with an old cell and a second address
that may be dangling. It allocates a numbered cell, checks freshness
and observes the old address. The footprint requires *some* fresh
numbered cell. The block frees the old address and returns unit.
Only the isolated numbered cell remains.

[`outside`][coverage] checks that the footprint permits different
keys even at a fixed witness. [The earlier passes][relay] stop at
allocation or require a trial omitting `opFresh`. `needs_fresh`
rules out **every** such trial. An ordinary reply can equal the
dangling parameter. Then the guard has no witness even on a larger
heap. The ordinary `congOp` premise cannot compare continuations
on that reply.

Save as `Client.lean`.

```lean
module
import Silmaril.SSA.BasePreservation.ObservedBlock.Example.Thms

open SSA SSA.Ref SSA.Std SSA.BaseStructure SSA.BasePreservation
open Escape ObservedBlock

example (k : ℕ) :
    let p := Example.code ℕ k
    ProducerTest.Escaping p ∧ ¬ AllocationKeys.Check false p.c ∧
      ¬ On (specs ℕ) (HeapTypicality.effects ℕ) (fun r => r ≠ .opFresh) (ProtectedNames.trial p) ∧
      Proven (ProducerTest.fresh p) :=
  ⟨Example.live ℕ k, (Example.outside ℕ k).1, Example.needs_fresh ℕ k,
    isolated (f := SEOp.alloc) (body := Example.dispose ℕ Example.Params) rfl
      (fun γ _ => Example.hidden ℕ k γ) ⟨Bool.noConfusion, trivial⟩ (Example.trial ℕ k)⟩

#check ObservedBlock.continuation
#check ObservedBlock.extract
#check ObservedBlock.equation
#print axioms SSA.BasePreservation.ObservedBlock.Example.comparison
```

```sh
mod=Silmaril.SSA.BasePreservation.ObservedBlock.Example.Thms
lake build --wfail +$mod
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh $mod
make check CHECK_TARGETS="+$mod"
```

See the [transitive axiom audit][audit] for the same import.

## Limits

An arbitrary inline continuation need not be a stoup substitution
of a movable label. Introducing that call inside the allocation by
ordinary congruence would again require the disabled reply. Swapping
two private keys in the output contract does not supply the missing
syntactic comparison. The two cells can coexist in one framed heap,
which defeats the [exit test][test]. For the [inline free](inline-loss.md),
even postcomposing with an arbitrary totally typed label cannot
recover any one-name replacement premise. Unconfined inhales in the block
also remain outside the comparison criteria. The
[independence proof](inline-independence.md) shows that the two
shifted spellings cannot be equated on the fresh inputs.

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[rules]: ../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean
[specs]: ../../../../Silmaril/SSA/Krishnaswami/Std/Specs/Defs.lean
[api]: ../../../../Silmaril/SSA/BasePreservation/ObservedBlock/Thms.lean
[defs]: ../../../../Silmaril/SSA/BasePreservation/ObservedBlock/Defs.lean
[obs]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ObservedBlock/Observation.lean
[proof]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ObservedBlock/Extract.lean
[example]: ../../../../Silmaril/SSA/BasePreservation/ObservedBlock/Example/Defs.lean
[coverage]: ../../../../Silmaril/SSA/BasePreservation/ObservedBlock/Example/Thms.lean
[test]: base-isolated-cell.md#exact-remaining-implication
[producer]: base-producer-test.md
[trial]: base-protected-names.md#exact-remaining-question
[keys]: isolated-allocation-keys.md
[relay]: base-observation-relays.md
[support]: base-address-test.md
[audit]: ../checks.md#checking-a-silmaril-checkout
