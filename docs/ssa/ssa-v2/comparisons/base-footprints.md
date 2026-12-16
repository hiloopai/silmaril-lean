# Base S2 · Keeping the fresh exit through ghost commands

Neel Krishnaswami’s *ssa-v2*, [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md),
`80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§3.8–3.10, 4.10, 6.1,
`notes/lab-assertions-theory.md` §1.3 and `lean/SSA/Ref/Sound.lean`.
These are new syntactic proofs for `Std.specs` with all five original
contracts, the empty equation table and `HeapTypicality.effects`.

**A producer can return a private name, use ghost code and need
both read-only invariance and effect transfer.** Check the parts
that can introduce names. Reuse a whole subderivation at an interface
that bounds the names passed to its exits.

| Question | [Public API in `SSA.BaseStructure.Standard.Footprints`][api] |
| --- | --- |
| Can we strengthen a producer’s fresh exit? | [`refine_exit`][replay] keeps the mode and grade under arbitrary simultaneous substitution. It needs a `Checked` typing and `Owned` input. Heap uniqueness suffices but is unnecessary. |
| Can we retain the replacement inference? | `target` and `reapply` use the original uniqueness and nonblocking premises. Reindex both caller typings as usual. The witness may collide with an added name. |
| Can we use this inside other proofs? | [`WithFootprints.weaken`, `substitute`][contexts] cover all four judgments. Use a checked producer or an earlier [live-name proof](base-live-names.md) at replacements. All other inferences are unrestricted. |
| Does this settle unrestricted S2? | **Open.** `obstruction` excludes a checked producer at **any** nonblocking grade from a failing [site](base-escape.md). [`no_coarse`][tests] shows that even a regular typing may lack such a certificate. The [forwarding equation](base-coarse-observe.md) still weakens. |

## Two ways to check a producer

* **By syntax.** [`Checked.of_region`, `of_label`][syntax] take a
  `NoTransfer` typing and [`Bounded` code][defs]. In an observation,
  every admitted heap uses names from the environment and the witness
  (`Owned`). Exactness per witness suffices. At inhale, both the
  result and the heap use names from the preceding environment
  (`Known`). At a paired total rule this includes the first binder.
  Exhale and fresh allocation need no extra tests. Both fix rules,
  active invariance, and both threads and the join of base `par`
  are covered. The parallel rule remains partial.
* **By inference.** Use `Checked.step` with only the [local checks][ghosts].
  At a subprogram with `Exits`, use the entire ordinary region or
  label typing under substitution. If the region grade is read-only,
  `FromHeap` also allows names of the returned heap in the argument.
  [An empty frame or read-only invariance][interfaces] carries the
  needed information to the exit. These subproofs can contain either
  effect transfer and unrestricted ghosts. `WithFootprints.region`,
  `label` and `readOnly` provide the ordinary substitutions.

The [escaping example][tests] releases a cell, reacquires and releases
a cell at an arbitrary address, then generates the result. Only the
unit return on the empty heap needs the interface test.
[`Escape.Test.needs_invariance` and `needs_transfer`][need] rule out
dropping either rule. `no_producer` excludes both earlier
`Standard.Producer` constructors. No claim about equations inside
parallel threads or the separate threaded judgments follows.

## Public client

```lean
import Silmaril.SSA.BaseStructure.Standard.Footprints.Examples.Thms

open SSA SSA.Ref SSA.BaseStructure SSA.BaseStructure.Standard
open SSA.BasePreservation SSA.BasePreservation.Escape

example (s : Site ℕ) (B : SSA.Std.sig.Ty)
    (d : On (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ) Footprints.NoTransfer s.produce)
    (ok : Footprints.Bounded s.c) (hl : Live.Tracked s.left) (hr : Live.Tracked s.right) :
    Proven (wk B s.equation) :=
  (Footprints.WithFootprints.replace s (Footprints.Checked.of_region d ok)
    (.previous hl) (.previous hr)).weaken B

example (γ : (SSA.Std.model ℕ).env [Addr]) :
    let c := Test.issue ℕ (Γ := [])
    Footprints.Checked (.reg .tot (Test.exit ℕ) c (Invariant.cell ℕ) Fx.detNb) ∧
      ¬ Producer (returnedName ℕ _) c (Invariant.cell ℕ) :=
  ⟨Footprints.issue, Footprints.no_producer γ⟩

#check Footprints.no_coarse (N := ℕ)
#check Footprints.WithFootprints.readOnly
#check Footprints.obstruction
```

```sh
mod=Silmaril.SSA.BaseStructure.Standard.Footprints.Examples.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
```

[api]: ../../../../../Silmaril/SSA/BaseStructure/Standard/Footprints/Thms.lean
[defs]: ../../../../../Silmaril/SSA/BaseStructure/Standard/Footprints/Defs.lean
[tests]: ../../../../../Silmaril/SSA/BaseStructure/Standard/Footprints/Examples/Thms.lean
[need]: ../../../../../Silmaril/SSA/BasePreservation/Escape/Test/Thms.lean
[contexts]: ../../../../../Silmaril/Proofs/SSA/BaseStructure/Standard/Footprints/Contexts.lean
[syntax]: ../../../../../Silmaril/Proofs/SSA/BaseStructure/Standard/Footprints/Syntax.lean
[interfaces]: ../../../../../Silmaril/Proofs/SSA/BaseStructure/Standard/Footprints/Interfaces.lean
[ghosts]: ../../../../../Silmaril/Proofs/SSA/BaseStructure/Standard/Footprints/Ghosts.lean
[replay]: ../../../../../Silmaril/Proofs/SSA/BaseStructure/Standard/Footprints/Replay.lean
