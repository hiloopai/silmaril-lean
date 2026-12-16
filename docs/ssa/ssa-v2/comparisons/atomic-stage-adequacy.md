# Atomic SSA derivations on the RA and strong SC pools

**Neel Krishnaswami** designed the atomic stage in *ssa-v2*,
`notes/concurrent/ra/cas.md` §8.2 item 11. He proved the operation clauses,
typed validity, framed world exit and **closed RA pool triple**. See the
[notice][notice] for the original pin `80df7eaef18731316a51ccf036a32b6eb662b033`,
permission and third-party credits.

**The same derivation gives partial correctness on strong SC.** Silmaril
also proves framed triples at every input of an open region or label. For
each strong SC exit, both pools can realize the **same** fresh representative
of the result and final heap, with the RA postcondition and frame intact.

## Proof index

| Source in `lean/SSA/RA/` | Krishnaswami's released results | Silmaril extension in `Silmaril.SSA.AtomicStageAdequacy` |
| --- | --- | --- |
| [`Atomic/StageSafety`][clauses], [`Atomic/StageInst` and `Atomic/StageSound`][sound] | `aSafety`, `iThr`, `iSafety`, `semUp_isemW`, `CDerOn.reg_valid_stage`, `lab_valid_stage` | [`region`, `label`][typing] consume the actual `SSA.Lockset.Ref.CDerOn` derivations. [`valid_world`, `valid_ra`, `valid_triples`][stage] accept stage validity directly. |
| [`Sched`, `WorldExit`][runs] | `RPoolExitsV.view_le_of`, `Good.done_frame`, `Good.exits_frame` | [`framed_exit`, `matched_frame`][world] include actual runs from the original inputs. [`valid_matched`][stage] applies the latter to a valid tree. |
| [`SafetyXRun`, `Atomic/StageSound`][runs] | `SSA.Designated.Ref.exitQ`, `plusW`, `aPart_run_triple`, `CDerOn.run_triple_atomic`, `run_triple_inst` | [`closed`][typing] uses the author's RA theorem. [`triples_of_ra`][stage] transfers either RA theorem using [`triple_below`][sc]. |
| [`Atomic/ObserveInst`][observe] | `FlipSem.obsLock_safe` with `Counting.flipSem` for the tree that allocates a lock, takes it, observes the protected bit and unlocks | [`lock_ra`, `lock_sc`][lock] preserve the entire initial memory or heap as a frame and give the bit postcondition. This example uses semantic safety directly. |

The stage clauses are at `ba3d87698082dbf9c06f1f019977db8371870361`,
the instance and typing at `e1f18b62aefa62af75276aac76d6e8d9d032bd37`,
and the framed RA theorems at `a7365905860f19ee096f2f44c2ade79b0b15e5a9`,
released unchanged at `1437ced5a34f59ff638b18c8e1dd785e2d748ac7`.
The stage API is in `SSA.Designated.RAV.Atomic`, with `IFam`, `IFml`
and `iapp` in `SSA.RAV.Atomic.Counting`.

## What the triples guarantee

- **Typing.** Names are infinite with decidable equality. Protocol application
  is equivariant and the formula type is inhabited. Use `aSpecs` and exclude
  `roInv`, `eqEffectReg` and `eqEffectLab` at flag `false`. Either mode
  yields **partial** correctness. The result imposes no extra effect-validity
  or simulation premise on the derivation.
- **Input.** Fix the environment and, for labels, the incoming exit. Every
  heap in the chosen precondition, with empty cells and thread resources and
  token `o`, must satisfy the input assertion. For `closed`, the token is
  `Obs.obs ⊤ ∅`. RA quantifies over `Join p g m` with `erase p` in the
  precondition and `Cur V p`. The frame `g` can be stale. SC quantifies
  over every compatible heap frame.
- **Machines.** `Tree.forget` drops thread formulas and keeps ghost actions.
  Safety uses `machWC` on memory with cells. The RA pool runs `machW`
  on histories and SC runs [`MixedSCBounds.sc`][bounds] on heaps.
  The physical observation tests the heap with empty cells. Both observation
  rules require functionality and `NoCell` on inhabited framed inputs.
  Dropping cells must preserve accepted witnesses. Other holdings may have cells.
- **Faults and exits.** [`Triples.ra` and `Triples.sc`][contracts] are
  `RPoolTripleV` and `Machine.withSched.Triple`. [`Triples.not_faults`][stage]
  excludes physical faults on every schedule. On return, the main part
  satisfies the assertion at the original token level with some final lockset.
  `plusW` requires currentness of that part, including its cell timestamps.
  `postSC_iff` gives a heap subpart. Neither assertion consumes the frame.
- **Freshness.** Equality of `Res.mk` binds allocated names in the result
  and final state together. [`fresh_exit`][fresh] and [`matched_exit`][match]
  replay steps avoiding any finite set and the names needed by the current
  invariant. The main RA view grows. In `valid_matched` the two runs have
  identical binders and values and the SC heap equals the erased RA memory.

The SC implication uses the lower simulation only. No consecutive-history or
CAS freshness premise is needed. Stale CAS failures can distinguish RA from
strong SC [in the reverse direction][bounds]. Neither triple establishes
termination, deadlock freedom, fairness or equivalence after deleting ghosts.

## Typed client

[This region][read] reads a single heap entry by guarded observation and
returns the computational argument. The ghost binder is absent from the
computational context. [`Read.triples`][example] uses a four-rule derivation
with no user axioms. [`Read.exits`][exits] exhibits successful runs, preserving
even the view. The machine can return the supplied value even when the
stored value differs. The precondition equates the two. If the address is
absent, [`Read.faults_missing`][exits] proves both pools can fault.

```lean
import Silmaril.SSA.AtomicStageAdequacy.Example.Thms
import Silmaril.SSA.AtomicStageAdequacy.Run.Thms
import Silmaril.SSA.AtomicStageAdequacy.Lock.Thms

open SSA SSA.RAV SSA.SepAlg Silmaril.SSA.AtomicStageAdequacy
open SSA.RAV.Atomic.Counting (IFam)
open SSA.Designated.RAV.Atomic (iThr)
open Silmaril.SSA.MixedSCBounds (sc)
open scoped ProdAlg

-- A single owned entry, arbitrary compatible history frame.
example (d : ℕ) (v : Val ℕ) (g m : Mem ℕ)
    (hj : Join (ofHeap (Heap.single d v)) g m) :
    let V := vofHeap (Heap.single d v)
    let s := St.init (Tree.forget ((Read.program (iThr ℕ)).den (((), d), v)))
    let R := Atomic.machW ℕ (IFam ℕ)
    let S := sc ℕ (IFam ℕ) (SSA.Ref.TyDen (Std.base ℕ))
    (¬ RPoolFaults R (s, Views.init V) m ∧ ¬ S.PoolFaults s (erase m)) ∧
      RPoolExitsV R (s, Views.init V) m ∅ v V m ∧ S.PoolExits s (erase m) ∅ v (erase m) := by
  have he := erase_join hj
  rw [erase_ofHeap] at he
  exact ⟨(Read.triples d v).not_faults (erase_ofHeap _) (cur_ofHeap _) hj,
    Read.exits (iThr ℕ) d v _ ⟨_, join_comm he⟩⟩

#check Silmaril.SSA.AtomicStageAdequacy.closed
#check Silmaril.SSA.AtomicStageAdequacy.matched_frame
#check Silmaril.SSA.AtomicStageAdequacy.lock_sc
```

Save the block as `Client.lean` and run these commands at the repository root.

```sh
make check CHECK_TARGETS="+Silmaril.SSA.AtomicStageAdequacy.Example.Thms +Silmaril.SSA.AtomicStageAdequacy.Run.Thms +Silmaril.SSA.AtomicStageAdequacy.Lock.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[clauses]: ../krishnaswami-stage-clauses.md
[sound]: ../krishnaswami-stage-sound.md
[runs]: ../krishnaswami-run-triples.md
[observe]: ../krishnaswami-run-safety.md
[typing]: ../../../../Silmaril/SSA/AtomicStageAdequacy/Typing/Thms.lean
[stage]: ../../../../Silmaril/SSA/AtomicStageAdequacy/Stage/Thms.lean
[contracts]: ../../../../Silmaril/SSA/AtomicStageAdequacy/Stage/Defs.lean
[world]: ../../../../Silmaril/SSA/AtomicStageAdequacy/World/Thms.lean
[sc]: ../../../../Silmaril/SSA/AtomicStageAdequacy/SC/Thms.lean
[lock]: ../../../../Silmaril/SSA/AtomicStageAdequacy/Lock/Thms.lean
[bounds]: mixed-sc-bounds.md
[fresh]: ../../../../Silmaril/SSA/AtomicStageAdequacy/Fresh/Thms.lean
[match]: ../../../../Silmaril/SSA/AtomicStageAdequacy/Match/Thms.lean
[read]: ../../../../Silmaril/SSA/AtomicStageAdequacy/Read/Defs.lean
[example]: ../../../../Silmaril/SSA/AtomicStageAdequacy/Example/Thms.lean
[exits]: ../../../../Silmaril/SSA/AtomicStageAdequacy/Run/Thms.lean
