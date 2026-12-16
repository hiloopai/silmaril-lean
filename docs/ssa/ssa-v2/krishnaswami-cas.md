# Neel Krishnaswami’s SSA calculus at bed92cca

**[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)**
wrote *ssa-v2* and its proofs. Silmaril publishes this adaptation
with his permission. The revision is
`bed92cca65c5cd18f093585f182c6932944f0ddc` (16 December 2026).
The original `80df7eaef18731316a51ccf036a32b6eb662b033` and
the other historical imports keep their meanings.

Import [`Silmaril.SSA.KrishnaswamiCAS.Thms`](../../../Silmaril/SSA/KrishnaswamiCAS/Thms.lean)
for all 669 source topics, including the earlier marked calculus.
Source paths below are relative to `lean/SSA/`. Use `open SSA`.

- [Compare-and-swap](#compare-and-swap) and [test-and-set locks](#a-test-and-set-lock)
- [From erased equations to observations](#from-erased-equations-to-observations)
- [Release/acquire soundness](#releaseacquire-soundness)
- [Revision and name tables](#revision-and-name-tables) and [verification](#checking-this-import)

See the [comparison of shared memory and program equality](comparisons/dec16-latest.md)
for Silmaril’s independent checks of the notes at this revision.

## Compare-and-swap

The six atomic topics follow `notes/concurrent/ra/cas.md`.
[RA/Atomic/Triple](../../../Silmaril/SSA/KrishnaswamiCAS/RA/Atomic/Triple/Defs.lean)
defines `SSA.RAV.Atomic.ATriple`. For any known names covering the
specified names and the initial view, a part satisfying the
precondition makes the tree safe at that view. The return post checks
the result, view and owned part. The stop post is empty.

The [CAS rule](../../../Silmaril/SSA/KrishnaswamiCAS/RA/Atomic/Rules/Thms.lean)
`ATriple.cas` starts with a token for a location and a resource
satisfying `P`. Write `Q(x)` for the invariant at value `x`.
For expected `w` and desired `w'`, prove at every view that
`P ∗ Q(w)` entails `Q(w') ∗ R`. The interpretation and both
resource predicates must be monotone in the view. The location and
the names in both values must be known. To learn a fact `φ(x)`
on mismatch, prove it whenever `Q(x)` is satisfiable.

| Reply | Resources on return |
| --- | --- |
| `Sum.inl x` | The token and `P`, with `x ≠ w` and `φ(x)` |
| `Sum.inr .unit` | The token and `R` |

The [independent machine examples](comparisons/cas-outcomes.md)
explain why a mismatch may observe an older value. `ATriple.readAt`
uses CAS with equal expected and desired values. Its success can still
extend the history. Even a mismatch can advance the view. In
[Krishnaswami’s two-message example (§8.1)](comparisons/cas-discard.md),
the program ignores the first reply. Silmaril’s `SSA.CASDiscard.exits_differ`
shows that deleting this CAS lets the next CAS return an older value
with the same final memory.

Exchange requires the resource transfer for **every** observed value.
Unsharing requires the full token and returns ordinary points-to
ownership together with the invariant.

## A test-and-set lock

[RA/Atomic/Lock](../../../Silmaril/SSA/KrishnaswamiCAS/RA/Atomic/Lock/Thms.lean)
uses a family whose value 0 protects `J`, whose value 1 requires
the empty part and whose other values are impossible. Acquisition
repeats exchange with 1 until it reads 0. On return it gives the
caller the token and `J`. One can carry a separate monotone resource
through the loop.

```lean
module
import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.Lock.Thms

open SSA Nom RAV RAV.Atomic
open scoped ProdAlg

example {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type}
    [Nominal 𝔸 Fam] [Nominal 𝔸 Fml] {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml}
    {app : Fam → Val 𝔸 → Fml} {Q : Fam} {J F : VAssn 𝔸 Fam Fml}
    {s : Finset 𝔸} {q : ℚ} {l : 𝔸}
    (L : LockFam semR app Q J) (hm : semR.Mono) (hl : l ∈ s) (hF : F.Mono) :
    ATriple semR app s (vstar (atTok Fml q l Q) F) (lockAt Fml l)
      (fun _ => vstar (vstar (atTok Fml q l Q) J) F) :=
  (L.lock hm hl).frame hF
```

`LockFam.newlock` needs known support of the family and precision
at each value. `unlock` requires `J` and distinguishes the two
previous values. `destroy` needs the full token. The
[Silmaril clients](../../../tests/ssa/krishnaswami/CASLocks.lean)
also combine creation with the earlier
[`aSafe_not_faults`](../../../Silmaril/SSA/Krishnaswami599/RA/Atomic/WorldAt/Thms.lean).
These are model triples. No fairness or termination of the spin loop
follows from them.

The [later allocation rule at `1e57f9a6`](krishnaswami-protocols.md#atomic-allocation-and-proof-reuse)
allows the family to depend on the fresh location and timestamp.
`SSA.RAV.Atomic.Protocols.ATriple.of_fixed` carries a triple from this
revision into that model.

| Source | Related results |
| --- | --- |
| [RA/Atomic/SafeLoop](../../../Silmaril/SSA/KrishnaswamiCAS/RA/Atomic/SafeLoop/Thms.lean) and [Triple](../../../Silmaril/SSA/KrishnaswamiCAS/RA/Atomic/Triple/Thms.lean) | `RSafeX.dagger`, `ATriple.dagger`, `ATriple.bind` and `ATriple.frame` lift iteration, sequencing and framing to safety or triples. |
| [RA/Atomic/Old](../../../Silmaril/SSA/KrishnaswamiCAS/RA/Atomic/Old/Thms.lean) | Triples for read, write, allocation and free. `aSafe_iff_of_noAt` identifies the two safety predicates on the same machine beside the cells when **no subtree** has an atomic root. |
| [RA/Atomic/SafeNodes](../../../Silmaril/SSA/KrishnaswamiCAS/RA/Atomic/SafeNodes/Thms.lean) | `RAV.rSafeX_fork`, `rSafeX_join` and the other thread and lock rules preserve the extended safety relation. |

## From erased equations to observations

The simply typed interpretation proposed at `d0f1526` now has proofs
for the thread-tree model. Follow `notes/concurrent/bridge.md` and
`notes/concurrent/equations.md` through these public headers.

| Source | Inference |
| --- | --- |
| [Sig/ToLab](../../../Silmaril/SSA/KrishnaswamiCAS/Sig/ToLab/Thms.lean), [ToLabSubst](../../../Silmaril/SSA/KrishnaswamiCAS/Sig/ToLabSubst/Thms.lean) | `ETm.toLab` translates erased terms to labels over `S.withThr`. Fork branches on the action result and gives the child a stop label. The translation respects renaming, value substitution and stoup substitution. |
| [Conc/EraseLab](../../../Silmaril/SSA/KrishnaswamiCAS/Conc/EraseLab/Thms.lean) | `ETm.den_toLab` relates the operational denotation to the interpretation in the indexed Elgot Freyd category of thread trees. `den_eq_interpL` states the region case at an environment. `den_eq_of_toLab` uses label soundness and uniqueness. |
| [Sig/ToLabEqv](../../../Silmaril/SSA/KrishnaswamiCAS/Sig/ToLabEqv/Thms.lean), [Conc/EraseSound](../../../Silmaril/SSA/KrishnaswamiCAS/Conc/EraseSound/Defs.lean) | `EEqv.toLab` transports an erased equation when every extra erased axiom translates to a label equation. `Ref.AxLab` is this condition at a thread model. `EEqv.den_eq` gives equal denotations, and `den_eq_noAx` needs no extra premise. |

For example, beta reduction preserves the tree even if the body forks.

```lean
module
import Silmaril.SSA.KrishnaswamiCAS.Thms

open SSA Nom

example {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type}
    [NomSepAlg 𝔸 W] {I : Marked.Ref.Model 𝔸 S W} {T : Marked.Ref.ThrModel I}
    {Γ : Ctx S} {l : S.LTy} {A : S.Ty}
    (v : Tm S .pure Γ A) (r : ETm S T.tid T.lck (A :: Γ) l .reg) :
    (ETm.app (.lam r) v).den T = (r.subst₁ v).den T :=
  EEqv.den_eq_noAx (.arr_beta r v)
```

For two valid refined regions, [`Ref.CtxEqAt.of_er_eeqv`](../../../Silmaril/SSA/KrishnaswamiCAS/Conc/EraseSound/Thms.lean)
uses an equation of their erasures to conclude equal scheduler
outcomes and absence of faults on both sides in typed contexts (R1′).
It needs `AxLab`, a nonempty formula type, machine equivariance,
locality, no invention, W1, valid specifications and semantic
agreement of valid endpoints of refined axioms. When both inner
equation-to-effect rules are disabled, `Marked.Ref.CCtxDer.out_eq_of_er_eeqv`
dispenses with refined axiom agreement. The premise on erased axioms
remains. Equality of annotated pools (R1) fails even for identical
erasures in the [checked lock example](comparisons/lock-annotations.md).

The [read-only fork and join example](comparisons/join-invariant.md)
shows a separate limit of whole-pool observations. The run returns
the original cell, but a safety proof at the join must admit every
part allowed by the handle formula.

## Release/acquire soundness

The [new proof](../../../Silmaril/SSA/KrishnaswamiCAS/RA/SafetyInst/Thms.lean)
of RA-T1 in `notes/concurrent/safety.md` applies generic
`Marked.Ref.CDerOn.soundIn` to `Ref.raSafety`. Use
`Marked.Ref.CDerOn.sound_ra_direct` or `RAV.sound_ra_std_direct`.
The [clients](../../../tests/ssa/krishnaswami/CAS.lean) verify that
the earlier and revised proofs have the same types. They require
the effect generators and laws for the enabled rules, including
effect preservation, determinacy and both fix-uniformity rules
where applicable. The generic theorem also takes valid specifications.
Its conclusion for an equation is RA validity of the two endpoints.

- In partial mode, [`Ref.raPart`](../../../Silmaril/SSA/KrishnaswamiCAS/RA/SafetyRel/Defs.lean)
  uses a current owned part with known support at a known view.
  [`RSafeD.forget_names`](../../../Silmaril/SSA/KrishnaswamiCAS/RA/SafeNames/Thms.lean)
  removes extra names when the retained names support the tree,
  view, part and posts. This uses equivariance and W1.
  [Thread rules](../../../Silmaril/SSA/KrishnaswamiCAS/RA/SafetyThread/Thms.lean)
  and iteration use RA safety directly. Actions still use their
  sequentially consistent (SC) specifications.
- In total mode, [`Ref.raSafetyTot`](../../../Silmaril/SSA/KrishnaswamiCAS/RA/SafetyInst/Defs.lean)
  transports SC safety along erasure. Forgetting totality, read-only
  invariance and the equation cases also use the SC comparison.
  These theorems concern the model over an SC machine. The atomic
  triples above have their own safety relation.

## Revision and name tables

The Git trees are `798557a305b8138503670f087c194d870403b53a` for
`lean/` and `fd647ebd66c6e39c327ca4aa1f519c4ca1cf8aaf` for `notes/`.
This cut is 40 commits after `d0f1526` and 16 after `ea086b8`.
All six new atomic topics arrived after `ea086b8`.

Apply the [file delta](delta-cas.tsv) and [name rules](cas-names.tsv)
after the tables for `d0f1526` in the [revision index](../../../NOTICES/KrishnaswamiSSA/README.md).
The delta covers 32 added and 63 modified Lean files, six new layout
and tooling files, and two new and 12 modified notes. Each Lean row
gives the public header. Other rows give digests only.

The source adds 267 public names, including 190 explicit theorems,
and moves 93 existing names. Ten of the new topics re-export earlier
declarations. Four [restriction map declarations](../../../Silmaril/SSA/KrishnaswamiCAS/Nom/Restriction/Thms.lean)
under `Marked.Nom.Res` put the nominal instance for the domain
before the codomain. The two `_direct` names select the new RA proof.
All older names remain usable. The umbrella also exports the new
model and context results under `Marked.Ref`. Narrow imports and
printed types can use the historical names.

## Checking this import

```sh
lake build --wfail +Silmaril.SSA.KrishnaswamiCAS.Thms
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiCAS.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/CASLocks.lean
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/CAS.lean
lake env lean -DwarningAsError=true -DautoImplicit=false --run tests/ssa/krishnaswami/ClosureAudit.lean 678 \
  KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked Krishnaswami599 Krishnaswami9BA \
  KrishnaswamiB387 KrishnaswamiDec16 KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
```

The [audit](../../../tests/ssa/krishnaswami/ClosureAudit.lean) includes nine
historical topics. It follows private proof bodies and permits only
`propext`, `Classical.choice` and `Quot.sound`.

The comparison of Lean 4.34.0 with the [library toolchain](../../../lean-toolchain)
matched all 18,567 public source-associated types, including 11,269
explicit theorems, and 2,711 definition values. After name translation
the destination kernel checked definitional equality for 880 types
and 283 values. The rest matched structurally. The comparison excludes
proof-term identity and private or compiler-generated helpers.
