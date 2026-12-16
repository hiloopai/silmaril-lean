# Neel Krishnaswami’s SSA calculus at 59941fd

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md) wrote
*ssa-v2* and the proofs described here. They are published with his
permission. This extension covers `59941fd89ed929b22063cc40433ed7d1e2c1b3ea`
(16 December 2026), with `lean/` tree
`1ba8b370686382b0b6b6dd7f6d757c5d9137a9db`. The
[original calculus](ssa-krishnaswami.md) remains at
`80df7eaef18731316a51ccf036a32b6eb662b033`. See also the
[preceding version](ssa-krishnaswami-9ba.md) and
[scholarly references](../ssa-v2/papers.md).

Import [`Silmaril.SSA.Krishnaswami599.Thms`](../../../Silmaril/SSA/Krishnaswami599/Thms.lean)
for all 637 source topics and the earlier calculi. Paths below are
relative to `lean/SSA/`. Declaration names are relative to `SSA`.
Silmaril contributors adapted the module and proof layout, kept earlier
names available and wrote the [clients](../../../tests/ssa/krishnaswami/Tip599.lean).

## Fault freedom of release/acquire pools

[RA/Atomic/World](../../../Silmaril/SSA/Krishnaswami599/RA/Atomic/World/Defs.lean)
defines `RAV.Good`. The thread parts, lock parts, extension and
environment join to a whole whose memory projects to the running
machine's memory. Each thread is safe at its own view. The extension
supplies an invariant and obligations for individual actions.

| Source | Public result | What the proof needs or returns |
| --- | --- | --- |
| [RA/Atomic/WorldStep](../../../Silmaril/SSA/Krishnaswami599/RA/Atomic/WorldStep/Thms.lean) | `RAV.Good.step`, `not_faults`, `done` | With W1 and growing exit and stop posts, a step allocating outside the known names preserves the world with a larger name set. Equivariance gives fault freedom for all runs. At a completed configuration the main result, view and part satisfy the exit post, and that part is a subpart of the whole. |
| Same | `RAV.rSafeD_not_faults` | With an empty extension this uses RA safety directly, without an SC comparison. It also requires a nonempty formula type, the frame join, empty handle and lock maps, and support of the whole within the known names. |
| [RA/Atomic/WorldAt](../../../Silmaril/SSA/Krishnaswami599/RA/Atomic/WorldAt/Part1/Thms.lean) | `RAV.Atomic.atExt`, `AGood.step`, `AGood.not_faults` | Atomic allocation, CAS, exchange and unsharing preserve the world. Its [invariant](../../../Silmaril/SSA/Krishnaswami599/RA/Atomic/WorldAt/Defs.lean) gives each location a history chain, resources satisfying the last entry’s assertion, satisfiability at every recorded value, and precision at all values. |
| [RA/Atomic/WorldAt](../../../Silmaril/SSA/Krishnaswami599/RA/Atomic/WorldAt/Thms.lean) | `RAV.Atomic.aSafe_not_faults` | For a single initial tree, use `ASafe599`, growing posts, a nonempty formula type, and an owned part joined to a frame. The whole must have known support and initially empty atomic cell, handle and lock maps. Then no run faults on the projected memory. |

The [allocation clause](../../../Silmaril/SSA/Krishnaswami599/RA/Atomic/Clauses/Defs.lean)
now requires `supp Q ⊆ D` for the chosen invariant family `Q`. The
clients derive the former `allocAtHolds` from `allocAtHolds599`. The
new fault-freedom theorem uses `ASafe599`. It does not establish
progress, termination or a triple for arbitrary programs typed only
in the earlier calculus.

## Erased equations, signatures and contexts

- [Sig/Conserv](../../../Silmaril/SSA/Krishnaswami599/Sig/Conserv/Thms.lean)
  proves `LEqv.toE_iff` for an empty family of erased axioms.
  `ETm.collapse` sends thread and lock formers to `LTm.omega` and
  retracts the embedding of the label calculus. For general axioms,
  `EEqv.collapse` requires a label equation for every collapsed axiom.
- [Sig/LTmMap](../../../Silmaril/SSA/Krishnaswami599/Sig/LTmMap/Thms.lean)
  proves `LEqv.map` and `LTm.toE_map`. Renaming respects the
  embedding. [Sig/Functor](../../../Silmaril/SSA/Krishnaswami599/Sig/Functor/Thms.lean)
  proves the identity and composition laws using heterogeneous equality.
- [Sig/SSubst](../../../Silmaril/SSA/Krishnaswami599/Sig/SSubst/Thms.lean)
  proves `EEqv.ssubst_right` for any axioms. Substituting into two
  equated terms uses stability of axioms under value and stoup
  substitution. `FlipAx.eqv_ssubst` discharges this premise for the
  four flip laws.

```lean
module
import Silmaril.SSA.Krishnaswami599.Sig.Conserv.Thms
import Silmaril.SSA.Krishnaswami599.Sig.LTmMap.Thms

open SSA

example {S S' : Sig} (f : Sig.Hom S S') {tid lck : S.Base}
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u v : LTm S Γ L P}
    (h : EEqv (fun {_ _} (_ _ : ETm S tid lck _ _ .reg) => False)
      (u.toE tid lck) (v.toE tid lck)) :
    LEqv (u.map f) (v.map f) :=
  LEqv.map f (LEqv.toE_iff.mp h)
```

[Conc/EraseLayers](../../../Silmaril/SSA/Krishnaswami599/Conc/EraseLayers/Thms.lean)
addresses operational observations. `Ref.CtxEqAt` requires equal scheduler
outcomes and no fault on either side in every typed context, from states
satisfing its precondition beside a frame.

| Direction | API and hypotheses |
| --- | --- |
| One erasure to contextual equality (R1) | `Ref.CtxEqAt.of_er_eq` needs two valid regions with **literally equal** erasures, valid specifications and agreement at the type for valid axiom endpoints. The machine is equivariant, local and invents no names. W1 and a nonempty formula type are required. `Ref.CCtxDer9BA.out_eq_of_er_eq` drops the axiom premise when neither inner effect-transfer rule is enabled. |
| Refined judgement to contextual equality (T3) | `Ref.CDerOn9BA.ctxEqAt_inner` uses the model and axiom hypotheses above. `ctxEqAt_thr` additionally requires the pool laws for the enabled law, determinacy and fix-uniformity rules. |
| Contextual equality to erased observations (R2) | `Ref.CtxEqAt.out_er` uses equivariance and W1. It gives equal outcomes and absence of faults for both erased, filled contexts. |

These results leave R1 for arbitrary `EEqv`-related erasures open at
this revision. In [Thread/UnitSeq](../../../Silmaril/SSA/Krishnaswami599/Thread/UnitSeq/Thms.lean),
`Pool.RoU.bind` proves sequencing for read-only units. It assumes W1,
persistence, equivariance, no invention, invariant formulas, known
support of the continuation and safety of the whole bind. The first
unit has an empty stop post. Check the continuation at the entry part
for each result to which the first unit is equivalent. The statement
does not give the sequencing laws for determinacy or nonblocking.

## Names and verification

Append the [path and SHA-256 table](../ssa-v2/delta-599.tsv)
and [name rules](../ssa-v2/599-names.tsv) to the
[preceding tables](ssa-krishnaswami-9ba.md#finding-names-and-checking-the-port).
Since `9ba67f0`, nine Lean files were added and 20 changed. The table
also identifies the 13 modified note files. Relative to the original pin,
151 Lean files were added, 152 changed and nine removed. All earlier
headers remain available.

[Sig/ETm](../../../Silmaril/SSA/Krishnaswami599/Sig/ETm/Thms.lean)
re-exports the syntax moved from `Conc/Erase`. The safety rules
`RAV.RSafeDF.rel_map599` and `above_map599` accept the new binder
order and use the earlier proofs. `frame_map` keeps its name. The
three earlier helpers `Ref.postT_set_subsetD16`, `postT_wkD16` and
`supports_postTD16` remain available. None of the older versions or
independent Silmaril proofs is replaced.

Comparing Lean 4.34.0 with the [library toolchain](../../../lean-toolchain)
matched 18,300 public source-associated types, including 11,079
explicit theorems, and 2,657 definition values. Of the declarations,
18,089 use earlier modules and 211 belong to this extension.
After name translation, 859 types and 277 values needed a destination
kernel check for definitional equality. The rest matched structurally.
All declarations are reachable from their indicated headers. The
[comparison limits](ssa-krishnaswami-9ba.md#finding-names-and-checking-the-port)
apply here too.

```sh
lake build --wfail +Silmaril.SSA.Krishnaswami599.Thms
lake env leanchecker --fresh Silmaril.SSA.Krishnaswami599.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/Tip599.lean
lake env lean -DwarningAsError=true -DautoImplicit=false --run tests/ssa/krishnaswami/ClosureAudit.lean 646 \
  Krishnaswami599 Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
```

The [audit](../../../tests/ssa/krishnaswami/ClosureAudit.lean) includes
the nine historical topics, follows private proof bodies and allows
only `propext`, `Classical.choice` and `Quot.sound`.
