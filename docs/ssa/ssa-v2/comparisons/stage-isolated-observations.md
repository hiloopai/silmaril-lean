# Base S2 · Stage an observation before releasing a cell

**Neel Krishnaswami**, *ssa-v2*, [notice][notice], revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. Compare
`notes/lab-assertions.md` §§4.8, 4.10 and 6.1,
`notes/lab-assertions-{theory,proof}.md` §1.3, and
`lean/SSA/Ref/{Sound,Replace}.lean`. The proofs and example below are new.

**The original comparison can hold even when every typing of the original
producer at the stronger exit fails.** This happens with an isolated heap
cell, unit result and the five unchanged action contracts. The proof
separates the observation from the work after it.

## Which claims hold?

| Claim | Result in [`SSA.BasePreservation.StagedObservation`][api] |
| --- | --- |
| Introduce a label after an observation and use its witness in the label body. | `stage_subst` proves that staging commutes with simultaneous substitution. `before_alloc` preserves the mode, grade and refinements and derives the equation. `through_alloc` also passes allocation in a proof without `opFresh`. |
| Use an observation with varying keys immediately before a heap change. | `comparison` proves the original [one-address comparison][residual] from the trial when the witness is allocated and the staged code passes the [key test][keys]. `isolated` covers arbitrary trial derivations when staging stops at allocation. `equation` works at any substitution and needs only totality at the ordinary exit, at any grade. |
| Reapply replacement to the same producer after adding a fresh parameter. | **False in general.** `Retain.forced`, `typed_iff` and `no_target` classify exits and rule out the stronger typing even in partial mode. The necessity proof allows any effect algebra. |
| Compare the two original programs after weakening anyway. | `Retain.remaining`, `resists` and `trial` verify a live isolated example outside the two previous code tests even after any `ChangeExits.Edit`. `comparison`, `specialized` and `call` prove its equation, including at every typed caller. |

## Why the spelling matters

[The program][defs] allocates two cells containing the same number.
Its observation names the first cell and requires a second cell at
*some* other key. It frees the observed cell and returns unit.
The second cell remains, with no incoming pointer.

* [Necessity][classification]. At an empty input every derivable exit
  accepts a numbered singleton at **every** key. In the observation
  premise the second key may differ from the actual allocated key.
  [Inversion][probe] chooses the first away from any requested key.
  Two cells exhaust the footprint, so no proof can keep the second
  aside in a frame. [Real returns][outcomes] exclude read-only
  invariance around the free and both allocation prefixes. Thus the
  new parameter itself must be an admissible output key.
* [Comparison][bind]. Make the observation return its witness to a
  label that performs the free. At the witness in the observation
  rule both spellings equal the body with that witness substituted.
  The observation on its own is read-only, so invariance retains
  the actual heap keys. [Replacement][comparison] works on this
  spelling. Transitivity gives the desired equation on the original.

**Limits.** Positive results use `Std.specs`, the empty equation table,
`HeapTypicality.effects` and infinite decidable names. [Staging][replay]
descends through sequential region constructors only. It leaves existing
labels and parallel nodes unchanged. The [base rules][rules] have ordinary
action congruence. Crossing allocation here requires a derivation excluding
`opFresh`, even in auxiliary premises. The subsequent retyping can use
`opFresh`. Other inhales, observations inside labels and observations
behind a necessary fresh allocation can still fail the key test.
[Passing witnesses to recursive labels](base-observation-relays.md)
also handles observations inside labels and pointers in returned
values or stored words, even when the private cell is absent.
An [inline observation after allocation](inline-independence.md) refutes unrestricted S2.

## Public client

```lean
import Silmaril.SSA.BasePreservation.StagedObservation.Thms

open SSA SSA.Std SSA.Ref SSA.BaseStructure SSA.BasePreservation Escape StagedObservation

example {Γ : Ctx sig} (p : Parameters.Code ℕ Γ)
    (h : AllocationKeys.Allocated p.P p.Q)
    (ready : AllocationKeys.Check false (stage true p.c))
    (d : On (specs ℕ) (HeapTypicality.effects ℕ) (fun a => a ≠ .opFresh) (ProtectedNames.trial p)) :
    Proven (ProducerTest.fresh p) :=
  comparison (fun a => (a rfl).elim) h ready d

-- The equation holds. Even a partial typing at the new fresh exit fails.
example (k : ℕ) :
    let p := Retain.code ℕ k
    let σ := Subst.ofRen (Ren.wk (Γ := []) (A := Addr))
    Proven (ProtectedNames.trial p) ∧ Proven (ProducerTest.fresh p) ∧
      ¬ Proven (.reg .part (.arr .unit (Standard.freshExit (p.Q.substS σ.lift.lift)) .one)
        (Retain.program ℕ k []).wk (Assn.emp.and .fresh) Fx.none) :=
  ⟨toDer (Retain.trial ℕ k), Retain.comparison ℕ k, Retain.no_target ℕ k (HeapTypicality.effects ℕ) .part Fx.none⟩

example (k : ℕ) {Γ : Ctx sig} (u : Parameters.Call (Retain.code ℕ k) Γ) {d e : Fx}
    (a : Proven (u.site d e).left) (b : Proven (u.site d e).right) :
    Proven (u.site d e).equation :=
  Retain.call ℕ k u a b
```

```sh
mod=Silmaril.SSA.BasePreservation.StagedObservation.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
make check CHECK_TARGETS="+$mod"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/BasePreservation/StagedObservation/Thms.lean
[defs]: ../../../../Silmaril/SSA/BasePreservation/StagedObservation/Defs.lean
[bind]: ../../../../Silmaril/Proofs/SSA/BasePreservation/StagedObservation/Bind.lean
[replay]: ../../../../Silmaril/Proofs/SSA/BasePreservation/StagedObservation/Replay.lean
[comparison]: ../../../../Silmaril/Proofs/SSA/BasePreservation/StagedObservation/Comparison.lean
[classification]: ../../../../Silmaril/Proofs/SSA/BasePreservation/StagedObservation/Classification.lean
[probe]: ../../../../Silmaril/Proofs/SSA/BasePreservation/StagedObservation/Probe.lean
[outcomes]: ../../../../Silmaril/Proofs/SSA/BasePreservation/StagedObservation/Outcomes.lean
[rules]: ../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean
[residual]: base-isolated-cell.md
[keys]: isolated-allocation-keys.md
