# Atomic safety with heap-only ghost observations

**Neel Krishnaswami** designed the stage, protocols, safety interface and
observation restriction in *ssa-v2*. See the [notice][notice] for credit and
third-party provenance. The [run release][runs] is
`5f29657e4c03b9bd407e591ba9a912bad3c82c35`.
Compare `notes/concurrent/ra/cas.md` §5.3 (R2), §8.2 item 9 and §10 item 5 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c` (plan decision 68).
The proofs and mixed counter client here are new Silmaril work.

**The stage preserves and reflects atomic safety. The unrestricted typed
`Observe` clause fails.** Decision 68 suffices to restore that clause.
The physical pool holds RA histories. Proofs also hold cells recording atomic
protocol shares. Both machines observe the last-value heap with an empty
cell map. Assertions still see the logical cells. A ghost read leaves the
memory and view unchanged, creates no names and returns a value to the
continuation. A failed read faults. It never blocks. Ordinary and atomic
instructions keep their released machine steps.

## What must survive cell erasure?

A family accepts resources indexed by the reply. A read searches for an
accepted subresource of the whole. Three conditions have different meanings.

| Condition | What it requires |
| --- | --- |
| `HeapOnly` | Every accepted resource already has empty cells. |
| `NoCell` | From membership of `(h,c)` at reply `b`, membership of `(h,emp)` at **the same** `b` follows. |
| `Visible` | If the whole admits a witness, the whole with empty cells admits some witness at the same reply. |

[Implications][vis] go down the table. For functional families,
[`visible_iff`][reply] characterizes equality of all replies and faults on
the two states. [`slice_read`][heap] shows that, under `NoCell`, taking the
heap slice of the family itself preserves the whole read, including failure
of functionality. The [examples][examples] separate `NoCell` from
`HeapOnly` using a family that accepts every resource.

## Proof index

Source file names below are relative to `lean/SSA/`. Public declarations
are in `Silmaril.SSA.MixedSafety`.

| Source and question | Checked result |
| --- | --- |
| `RA/Atomic/GhostMach` · Does the ghost step need a full RA-to-SC comparison? | [`ghost_reply`, `ghost_step`, `stutters`, `viewGrows`][machine] use the support law `W1` of the observed algebra and any projection. [`equivariant`, `noInvent`][laws] inherit each law with an equivariant projection, independently of the auxiliary machine. |
| `RA/Atomic/{Safe,SafeNames,Relabel}` · Can extra clauses be transported? | [`relabel_safe`, `relabel_iff`][relabel] pull back both clauses and machine. Bijective replies suffice forward. Reflection also uses injectivity on kinds and arguments. [`ghostFamily`][family] inherits the three name laws and has no ghost clauses. [`atomic_iff`][stage] applies to all embedded trees with both posts unchanged. |
| `RA/Atomic/{RelabelSound,GhostMach}` · What happens to existing heap tests? | [`heap_iff`, `restrict_machG`][incl] give safety in both directions for lifted families and recover the exact R2 machine, respectively. They include trees with ghost nodes. |
| `RA/Atomic/{Clauses,WorldAt,WorldStep}` · Which machine runs the pool? | [`beside`, `world`][world] lift the comparison through the **same** observation and keep the invariant. [`stageWorld`][defs] reuses all four protocols. [`initial`, `not_faults`, `exits`][stage] give physical pool adequacy from a good world for posts monotone in known names. Every exit has a nominally equal representative satisfying the post. |
| `RA/SafetyRel`, `Generic/Calculus/Conc/SafetyNode` · How does typed validity reach the pool? | [`aPart_iff`, `region_good`][typed] interpret the actual region denotation by a signature map. The latter uses bijective replies, a known current holding in the precondition, compatible parts, the atomic invariant, empty handle and lock maps, and known names. [`aPart_observe`][typed] discharges the machine obligations of the guarded rule for arbitrary continuations. |
| `RA/Atomic/InstCounter` and the standard `ptValF` · Can an observation affect the result? | [`observe_iff`, `readAfter_safe`][after] give the exact framed node test and a composition rule. [`countRead_safe`][counter] frames the initial memory across Krishnaswami’s `countUse`, then pairs its result with a lookup. `countRead_not_faults` covers any initial entry. `countRead_exits` recovers an initial number exactly. |

## Failure and limits

[`needsCell`][test] asks only that some cell exist and returns unit. It is
functional. One full cell, the empty history and a continuation returning
unit witness [`aPart_not_observe`][typed]. The holding satisfies the
precondition, yet the pool cannot see a cell. `no_safety` rules out the
unchanged `Safety` bundle **for this relation**, in either mode and for
any instruction specifications. If the machine of parts reads cells,
`no_beside_logical` refutes `Beside.fault` for every memory map. These
fields quantify over holdings or memories without a pool invariant.
The counterexample makes no reachability claim.

The repaired rule requires `NoCell` and functionality when the precondition
is inhabited. Region adequacy here starts from semantic validity.
For a [proof from guarded typings](mixed-derivations.md), check instruction
and observation compatibility and, if using `roInv`, the `ReadOrbit`
condition. Neither result guarantees termination, fairness or erasure of
arbitrary ghost-dependent branches. The concrete counter theorem constrains
every exit without requiring that one exists.

## Try the public imports

```lean
import Silmaril.SSA.MixedSafety.Thms
import Silmaril.SSA.MixedSafety.Counter.Thms

open SSA SSA.RAV SSA.Nom SSA.RAV.Atomic.Counting Silmaril.SSA.MixedSafety

example (l : ℕ) (V : RA.View ℕ) :
    ¬ RPoolFaults (pool ℕ (IFam ℕ) (sorts ℕ))
      (St.init (Tree.forget (countRead l)), Views.init V) (ofHeap (Heap.single l (.num 17))) := by
  apply countRead_not_faults (v := .num 17) _ V
  simp [erase_ofHeap, Heap.single_val]

#print axioms aPart_observe
#print axioms no_safety
#print axioms countRead_exits
```

From the repository root, run `make check CHECK_TARGETS=+Silmaril.SSA.MixedSafety.Examples`.
To replay each new module on top of its imports, run

```sh
find Silmaril/SSA/MixedSafety Silmaril/Proofs/SSA/MixedSafety -name '*.lean' |
  sed 's,\.lean$,,;s,/,.,g' |
  lake env xargs -n1 sh -c 'SILMARIL_REPLAY_MODULE="$1" lean tools/compiler-explorer/Replay.lean' _
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[runs]: ../krishnaswami-runs.md
[vis]: ../../../../Silmaril/SSA/MixedSafety/Visibility/Thms.lean
[reply]: ../../../../Silmaril/SSA/MixedSafety/Reply/Thms.lean
[heap]: ../../../../Silmaril/SSA/MixedSafety/Heap/Thms.lean
[examples]: ../../../../Silmaril/SSA/MixedSafety/Examples.lean
[machine]: ../../../../Silmaril/SSA/MixedSafety/Machine/Thms.lean
[laws]: ../../../../Silmaril/SSA/MixedSafety/Laws/Thms.lean
[relabel]: ../../../../Silmaril/SSA/MixedSafety/Relabel/Thms.lean
[family]: ../../../../Silmaril/SSA/MixedSafety/Family/Thms.lean
[stage]: ../../../../Silmaril/SSA/MixedSafety/Stage/Thms.lean
[incl]: ../../../../Silmaril/SSA/MixedSafety/Inclusion/Thms.lean
[world]: ../../../../Silmaril/SSA/MixedSafety/World/Thms.lean
[defs]: ../../../../Silmaril/SSA/MixedSafety/Stage/Defs.lean
[typed]: ../../../../Silmaril/SSA/MixedSafety/Interface/Thms.lean
[after]: ../../../../Silmaril/SSA/MixedSafety/After/Thms.lean
[counter]: ../../../../Silmaril/SSA/MixedSafety/Counter/Thms.lean
[test]: ../../../../Silmaril/SSA/MixedSafety/CellTest/Defs.lean
