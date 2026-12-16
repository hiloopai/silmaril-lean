# Neel Krishnaswami’s SSA calculus at d0f1526

Import [`Silmaril.SSA.KrishnaswamiAtomic.Thms`](../../../Silmaril/SSA/KrishnaswamiAtomic/Thms.lean)
for *ssa-v2* at `d0f15269497719d2a8091ced09a7ffb75c61d348`
(16 December 2026). **Neel Krishnaswami** wrote the calculus and its
proofs. Silmaril publishes them with his permission and supplies the
descriptive names and clients below. See the [notice and version index](../../../NOTICES/KrishnaswamiSSA/README.md)
for the [original import](ssa-krishnaswami.md) at
`80df7eaef18731316a51ccf036a32b6eb662b033` and third-party credits.

## Changes since 97309f8

Across 14 commits, nine Lean files were added, nine changed and 12
notes changed. The public interface gained 200 names, including 129
explicit theorems. Eleven existing names have revised implementations.
The [preceding marked import](ssa-krishnaswami-marked.md) still works on
its own. All new proofs are in the [59941fd import](ssa-krishnaswami-599.md),
which has the same `lean/` tree as this revision.

Use `open SSA` for the names below. Paths are relative to `lean/SSA/`.

| Source | What you can prove |
| --- | --- |
| [RA/Atomic/World, WorldStep, WorldAt](ssa-krishnaswami-599.md#fault-freedom-of-releaseacquire-pools) | `RAV.Atomic.aSafe_not_faults` gives fault freedom from `Marked.RAV.Atomic.ASafe`. The initial whole joins the owned part to a frame, has known support and has empty atomic cell, handle and lock maps. Both posts grow with the known names and the formula type is nonempty. |
| [Conc/EraseLayers](../../../Silmaril/SSA/Krishnaswami599/Conc/EraseLayers/Thms.lean) | `Ref.CtxEqAt.of_er_eq` compares valid regions with identical erasures in typed contexts. `Marked.Ref.CDerOn.ctxEqAt_thr` starts from a derived thread equation. `Ref.CtxEqAt.out_er` gives equal scheduler outcomes and no faults for both erased, filled contexts. |
| [Sig/Conserv, LTmMap, Functor, SSubst](ssa-krishnaswami-599.md#erased-equations-signatures-and-contexts) | `LEqv.toE_iff` reflects equations of embedded labels with no extra erased axioms. `LEqv.map` changes signature. `FlipAx.eqv_ssubst` permits stoup substitution on both sides of a flip equation. |
| [Thread/UnitSeq](../../../Silmaril/SSA/Krishnaswami599/Thread/UnitSeq/Thms.lean) | `Pool.RoU.bind` composes read-only units when the whole bind is safe and the continuation satisfies the unit premise at the entry part. See the [full hypotheses](ssa-krishnaswami-599.md#erased-equations-signatures-and-contexts). |

### Choosing the safety predicate

`RAV.Atomic.ASafe` retains its earlier meaning. With
`Marked.RAV.Atomic.ASafe`, allocation also requires the chosen
invariant family to have support within the known names. One can
forget this premise in the allocation clause.

```lean
module
import Silmaril.SSA.KrishnaswamiAtomic.Thms

open SSA Nom RAV RAV.Atomic
open scoped ProdAlg

example {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type}
    [Nominal 𝔸 Fam] [Nominal 𝔸 Fml] {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml}
    {app : Fam → Val 𝔸 → Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
    {p : APart 𝔸 Fam Fml} {v : Val 𝔸} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml 𝔸}
    (h : Marked.RAV.Atomic.allocAtHolds semR app v D V p K) :
    RAV.Atomic.allocAtHolds semR app v D V p K := by
  obtain ⟨Q, _, hv, hk⟩ := h
  exact ⟨Q, hv, hk⟩
```

The [client](../../../tests/ssa/krishnaswami/Atomic.lean) also applies
fault freedom with an empty stop post and a growing exit post. This
does not imply termination or freedom from blocking.

### Decision 57 and the limits of erasure

Only `notes/lab-assertions-fork.md` changed after `59941fd`.
Decision 57 proposes relating the concurrent monads to categorical
models and interpreting simply typed erased terms in their Kleisli
categories. The [segment laws](../../../Silmaril/SSA/Krishnaswami/Seg/Elgot/Thms.lean)
are available. This revision supplies no Lean proof of that bridge
and makes no such claim for refinements, effects or ownership.

The decision also cites `notes/concurrent/equations.md` §4.16.
Krishnaswami points out that erasure forgets the invariant on
`newlock`, so equality of erasures need not give equality of pools.
The checked upward result uses **contextual equality** and literal
equality of erasures. It needs machine equivariance, locality, no
invention, W1, a nonempty formula type, valid specifications and semantic
agreement of valid axiom endpoints. With both inner equation-to-effect
rules disabled, `Marked.Ref.CCtxDer.out_eq_of_er_eq` dispenses with
axiom agreement. The thread-equation result also needs pool laws for
the enabled law, determinacy and fix-uniformity rules. There is no
general lifting theorem for arbitrary `EEqv` in this import.

## Source index and checks

The `lean/` tree is `1ba8b370686382b0b6b6dd7f6d757c5d9137a9db`.
The `notes/` tree is `b57eafbececdc286bfcf912ba03defd48c98513b`.
Apply the [final file delta](../ssa-v2/delta-atomic.tsv) after
the [59941fd file and name tables](ssa-krishnaswami-599.md#names-and-verification).
Only the umbrella changes its public header. Narrow imports, historical
kernel names and independent Silmaril proofs are unchanged.

The import covers 637 source topics. Comparing the two Lean toolchains
matched all 18,300 public source-associated types, including 11,079
explicit theorems, and 2,657 definition values under the
[comparison limits](ssa-krishnaswami-9ba.md#finding-names-and-checking-the-port).
All 2,043 names with a `9BA` or `599` component suffix resolve under
`SSA.Marked` with their source spelling. The 18 new exports introduce
no kernel constants. Lean may print the underlying historical names.

```sh
lake build --wfail +Silmaril.SSA.KrishnaswamiAtomic.Thms
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiAtomic.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/Atomic.lean
lake env lean -DwarningAsError=true -DautoImplicit=false --run tests/ssa/krishnaswami/ClosureAudit.lean 646 \
  KrishnaswamiAtomic KrishnaswamiMarked Krishnaswami599 Krishnaswami9BA \
  KrishnaswamiB387 KrishnaswamiDec16 KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
```

The [audit](../../../tests/ssa/krishnaswami/ClosureAudit.lean) includes
nine historical topics, follows private proof bodies and permits
only `propext`, `Classical.choice` and `Quot.sound`.
