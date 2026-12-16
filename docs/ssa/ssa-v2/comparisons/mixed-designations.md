# Mixed atomic safety with independent signature designations

**Neel Krishnaswami** designed *ssa-v2* and proved the underlying calculus,
atomic protocol and pool laws. See the [notice][notice], the [run-safety
release][runs] at `1df3cb17934d33043540b19d20eeca6dc938c1b3` and the
[designation release][release] at `311db28ddf11fee11b2e8cc2f9234134fc68839f`.
The transport, safety criterion and client below are Silmaril extensions
of the [guarded adequacy result][earlier].

**Splitting the designated names preserves the mixed safety interface.**
Fix a signature, a base designation (choice and location) and independently
a thread designation (thread and lock). No inequality between sorts is
required. The corresponding guarded model has these very fields.
Changing the designated names of an existing derivation is outside this
result.

## From a typing to a pool

Import `Silmaril.SSA.MixedDesignations.Thms`. For
`SSA.Designated.Ref.CDerOn H E Ax R`, [`region_good` and `label_good`][main]
give `MixedDerivations.Starts` on the designated term's own denotation.
For full `CDer`, use `hd.toOn`. The hypotheses are as follows.

1. [`Compatible`][compat] requires bijective replies of the action map,
   equivariant protocol application, preservation of licensed functional
   observations after dropping cells, and [`Fits`][fits] at each isolated
   instruction, including its freshness flag.
2. Supply `R false .roInv → ReadCheck T f app H E Ax R`. No extra
   test is needed when this rule is disabled. Both typing-side effect
   conversions keep a typing of the same term.
3. [`Initial`][initial] joins the current holding, invariant reserve and
   frame into a whole with no outstanding handles or locks. Known names
   cover the view, held part, whole, environment and any label argument.
   The projected part with its obligation token meets the entry assertion.
   The thread formula type is inhabited.

In either typing mode, [`Starts.not_faults` and `Starts.exits`][world]
give partial safety for the relabelled pool. Every exit has a representative
of the same nominal result with a current holding in the typed post. Private
names can be renamed and the obligation set can change at the same level.
This gives no termination, deadlock freedom, effect soundness or equational
validity. Krishnaswami's `CDerOn.reg_validRuns` and `lab_validRuns` in
`SC/Conc/SoundRuns` interpret SC runs under [separate premises][runs].

## What survives the change of indices?

Source paths below are relative to `lean/SSA`. See also
`notes/concurrent/ra/cas.md` §8.2 item 9 and `notes/concurrent/ra/plan.md`
decision 68.

| Krishnaswami's interface | Checked correspondence |
| --- | --- |
| `Generic/Calculus/{Ref,Conc}/Model` | [`pack`, `packThreads`][model] use the released `indexEquiv` inverses. [`pack_val`][val] preserves open pure evaluation. [`pack_pre`, `pack_post`, `pack_handle`, `pack_cell`][contracts] identify assertions at the same environment. |
| `Generic/Calculus/Conc/{SafetyNode,SafetyModes,EffAlg}` | [`indexSafety`, `indexModed`][interface] use the same trees, holdings, erasure and knowledge tests. Agreement of instruction contracts and freshness suffices. [`compatible_iff`][compat] allows different equation tables. [`indexEffects`][effects] preserves grades and the order at the packed assertion, including under substitution. |
| `RA/Atomic/StageErase`, `Generic/Calculus/Conc/Rules` | [`current_iff`, `logical_eq`, `meaning_iff`][policy] identify the view condition with `CurC` and the logical projection with `eraseC`, retaining cells and thread tokens. Physical ghost reads use the heap with an empty cell map. |
| `Generic/Calculus/Conc/MetaRules` | [`typing_iff`, `typing_all_iff`][typing] characterize safety of **all typed trees** by the [read-only test][test] when invariant strengthening is enabled. The induction uses the designated rule lemmas, with the original derivation and its own axiom tables. |

Two shortcuts would lose essential conditions.

* `observe` and `congObserve` require functionality and `I.Observable`
  wherever the framed precondition is inhabited. [`observations_of_noCell`][policy]
  suffices even when the frame owns cells. `pack` preserves the policy.
  `I.restate` takes the default `True` even at the same algebra.
  `restate_not_visible` uses a protocol value and a name to exhibit the
  failure. A unit family requiring a cell reads successfully on a full
  share and has no witness with the cells dropped.
* An effect grade can misclassify allocation. `ReadCheck` tests each
  derivable, already valid read-only region. Strengthen its post by the
  orbit of the logical input including the obligation, under permutations
  fixing the environment. It suffices to test the union of the supports
  of the environment, view and held part. [`retain`][typing] extends this
  to any larger known set and any equivariant invariant. Necessity follows
  by applying `roInv` to the orbit with an empty frame.

## Returning client

[`Allocation.derived`][example] allocates a protocol cell, frames the full
share around a heap observation, then jumps with the fresh address.
`den_eq` identifies the entire annotated tree with the guarded client's.
`good` uses the designated derivation. `exits` reuses the physical run
and avoids any finite set of names. `allocation_not_ro` rules out a
read-only grade on that instruction under the unrestricted check.
`incompatible_grade` transports an algebra that violates the check.

```lean
import Silmaril.SSA.MixedDesignations.Allocation.Thms

open SSA SSA.RAV Silmaril.SSA.MixedDesignations
open Silmaril.SSA.MixedDesignations.Allocation
open Silmaril.SSA.MixedDerivations.Allocation (actions replies inputs view owned)
open scoped ProdAlg

example (d : ℕ) (v : Val ℕ) :
    ¬ RPoolFaults (Atomic.machW ℕ Unit)
      (Silmaril.SSA.MixedDerivations.start (packThreads threads) actions replies
        (program.den (inputs d v)), Views.init (view d v)) (owned d v).1.1 :=
  (good d v).not_faults

#check Allocation.exits
#print axioms typing_all_iff
#print axioms region_good
#print axioms label_good
#print axioms restate_not_visible
#print axioms Allocation.incompatible_grade
```

Build the client and replay the new modules on their imports.

```sh
make check CHECK_TARGETS=+Silmaril.SSA.MixedDesignations.Allocation.Thms
find Silmaril/SSA/MixedDesignations Silmaril/Proofs/SSA/MixedDesignations -name '*.lean' |
  sed 's,\.lean$,,;s,/,.,g' |
  lake env xargs -n1 sh -c 'SILMARIL_REPLAY_MODULE="$1" lean tools/compiler-explorer/Replay.lean' _
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[runs]: ../krishnaswami-run-safety.md
[release]: ../krishnaswami-designations.md
[earlier]: mixed-derivations.md
[main]: ../../../../Silmaril/SSA/MixedDesignations/Thms.lean
[compat]: ../../../../Silmaril/SSA/MixedDesignations/Defs.lean
[fits]: ../../../../Silmaril/SSA/MixedDerivations/Instruction/Defs.lean
[initial]: ../../../../Silmaril/SSA/MixedDerivations/World/Defs.lean
[world]: ../../../../Silmaril/SSA/MixedDerivations/World/Thms.lean
[model]: ../../../../Silmaril/SSA/MixedDesignations/Model/Defs.lean
[val]: ../../../../Silmaril/SSA/MixedDesignations/Model/Thms.lean
[contracts]: ../../../../Silmaril/SSA/MixedDesignations/Contracts/Defs.lean
[interface]: ../../../../Silmaril/SSA/MixedDesignations/Interface/Thms.lean
[effects]: ../../../../Silmaril/SSA/MixedDesignations/Effects/Thms.lean
[policy]: ../../../../Silmaril/SSA/MixedDesignations/Policy/Thms.lean
[typing]: ../../../../Silmaril/SSA/MixedDesignations/Typing/Thms.lean
[test]: ../../../../Silmaril/SSA/MixedDesignations/Typing/Defs.lean
[example]: ../../../../Silmaril/SSA/MixedDesignations/Allocation/Thms.lean
