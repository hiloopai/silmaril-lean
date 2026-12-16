# When outer determinacy reverses refinement

**Neel Krishnaswami**, [*ssa-v2*][notice],
`notes/concurrent/equations.md` §4.10 and
`notes/concurrent/refinement.md` §§1.2–1.3, 4.5, 4.13 at
`2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`.
The calculus, SC semantics and [open obligation][field] are his.
These are new proofs on the [interpreted][syntax] and [designated][des] releases.

**Yes for the standard SC heap.** Take two regions at the same precondition.
If choosing nondeterministically between them equals the second region,
the second has total typing and deterministic effect, and the first has
nonblocking effect, the regions are equal. This discharges `DetSound` as
stated, including when the terminating region allocates. It also gives
both directions of the [run order][r0] at every satisfying input and
every admissible set of known names.

## Which premises matter?

| Interpretation | Obligation and entry points |
| --- | --- |
| Released four observations | [Interpreted][int] and [designated][dsg] `Ref.Guarded.pool_detSound` prove the exact field. `det_pool_runs` omits the upper nonblocking annotation and allows separate label types for the effect and totality checks. |
| [Five observations][guard] | [`det_of_choice`][five] needs **neither** nonblocking annotation. Both partial typings follow from the choice equation. |
| Arbitrary proof trees | [`DerDet`][der] keeps the original `CStep.det`, both nonblocking premises, the outer lock-exchange guard and all inner rules. `original` forgets the guard. `sound`, `EquationDet.region_runs` and `label_runs` compose the new step with the old ones. |
| [Standard model][std] | `sound_of_no_fixUnif` proves four-observation T2 with all thread laws. The designated `out_ctx_of_no_fixUnif` gives equal scheduler outputs and fault freedom after substitution into any typed context. Only the equation's rule set excludes [unrestricted outer uniformity](outer-uniformity.md). |

The machine assumptions are W1, equivariance, no invention of names,
local actions and I0 (no defined response set is empty). The standard
heap discharges them. The five-observation derivation theorem also
uses the [existing contract on input axioms and specifications][guard].
The scheduler corollary compares the released `out`. It imposes no
fairness. The [two-half-share exchange][guard] still prevents lifting
*every* four-observation derivation to five.

## Why the argument works

1. Choice gives the lower-to-upper order. For the four tests, the lower
   nonblocking effect [excludes joint deadlock][nb] along every run.
   Krishnaswami's invariant `NbInv` follows children too. Under I0 a
   safe, live, disabled thread off bottom must be at a waiting acquire
   or join. At either segment end the invariant enables a step.
2. Upper determinacy at the empty stop post forces every reachable end
   of its first segment to return. [`cut_representation`][seg] extracts
   the deterministic base tree `Tree.exits` using Krishnaswami's
   `DetU.of_ends` argument. `exits_terminates` transfers absence of
   divergence from the cut, supplied by total typing.
3. [Typed segment comparison][p7] and [open-pool reversal][rev] supply
   the opposite order. The latter guide also gives a strict divergent
   example. No termination claim for arbitrary total-typed open waits
   is needed. `reverse_runs` needs tree safety only on the upper side.

## Reproduce

Save the following client as `Client.lean` and run from the project root.

```sh
m=Silmaril.SSA.Refinement.Outer.Standard.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$m"
```

```lean
module
import Silmaril.SSA.Refinement.Outer.Standard.Thms

namespace SSA.Designated.SC.Std
open _root_.SSA.Designated.Ref

example : (poolEq ℕ).DetSound (effSem ℕ) := detSound_std

-- Keep every inner rule and every outer rule except unrestricted fixUnif.
example {j : CEqJ (thr ℕ)}
    (h : CDerOn (specs ℕ) (eff ℕ) (ax ℕ)
      (fun b c => b = true → c ≠ .fixUnif) (j.judg true)) : j.Holds (poolEq ℕ) :=
  sound_of_no_fixUnif (fun f => f rfl rfl) h
end SSA.Designated.SC.Std

namespace SSA.Interpreted.Ref.Guarded
open _root_.SSA.Interpreted.SC.Std

example : ((Standard.conditions ℕ).outer (thr ℕ)).DetSound (Standard.conditions ℕ).eff :=
  detSound (Standard.conditions ℕ)

example {e : CEqJ (thr ℕ)} (h : EquationDet (specs ℕ) (eff ℕ) (ax ℕ) e) :
    CEq (specs ℕ) (eff ℕ) (ax ℕ) true e ∧ e.Holds ((Standard.conditions ℕ).outer (thr ℕ)) :=
  ⟨DerDet.original h, h.sound (Standard.conditions ℕ) (Standard.inputs ℕ)⟩
end SSA.Interpreted.Ref.Guarded
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[field]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/EqUnif/Defs.lean
[syntax]: ../krishnaswami-syntax.md
[des]: ../krishnaswami-designations.md
[r0]: ../../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeR/Defs.lean
[guard]: guarded-equations.md
[int]: ../../../../Silmaril/SSA/Refinement/Outer/Interpreted/Thms.lean
[dsg]: ../../../../Silmaril/SSA/Refinement/Outer/Designated/Thms.lean
[five]: ../../../../Silmaril/SSA/Refinement/Outer/Det/Thms.lean
[der]: ../../../../Silmaril/SSA/Refinement/Outer/Der/Thms.lean
[std]: ../../../../Silmaril/SSA/Refinement/Outer/Standard/Thms.lean
[nb]: ../../../../Silmaril/SSA/Refinement/Outer/Progress/Thms.lean
[seg]: ../../../../Silmaril/SSA/Refinement/Outer/Segment/Thms.lean
[p7]: typed-endpoints.md
[rev]: deterministic-pools.md
