# Neel Krishnaswami’s SSA calculus at bed92cca

**[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)**
wrote *ssa-v2* and its proofs. Silmaril publishes this adaptation
with his permission. The revision is
`bed92cca65c5cd18f093585f182c6932944f0ddc` (16 December 2026).
The original `80df7eaef18731316a51ccf036a32b6eb662b033` and
the other historical imports keep their meanings.

Import [`Silmaril.SSA.KrishnaswamiCAS.Thms`](../../../Silmaril/SSA/KrishnaswamiCAS/Thms.lean)
for the atomic triples and fault-freedom theorem. Source paths below
are relative to `lean/SSA/`.

## Compare-and-swap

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
extend the history. Exchange requires the resource transfer for
**every** observed value. Unsharing requires the full token and
returns ordinary points-to ownership together with the invariant.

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

| Source | Related results |
| --- | --- |
| [RA/Atomic/SafeLoop](../../../Silmaril/SSA/KrishnaswamiCAS/RA/Atomic/SafeLoop/Thms.lean) and [Triple](../../../Silmaril/SSA/KrishnaswamiCAS/RA/Atomic/Triple/Thms.lean) | `RSafeX.dagger`, `ATriple.dagger`, `ATriple.bind` and `ATriple.frame` lift iteration, sequencing and framing to safety or triples. |
| [RA/Atomic/Old](../../../Silmaril/SSA/KrishnaswamiCAS/RA/Atomic/Old/Thms.lean) | Triples for read, write, allocation and free. `aSafe_iff_of_noAt` identifies the two safety predicates on the same machine beside the cells when **no subtree** has an atomic root. |
| [RA/Atomic/SafeNodes](../../../Silmaril/SSA/KrishnaswamiCAS/RA/Atomic/SafeNodes/Thms.lean) | `RAV.rSafeX_fork`, `rSafeX_join` and the other thread and lock rules preserve the extended safety relation. |

## Checking this import

```sh
lake build --wfail +Silmaril.SSA.KrishnaswamiCAS.Thms
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiCAS.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/CASLocks.lean
lake env lean -DwarningAsError=true --run tests/ssa/krishnaswami/ClosureAudit.lean 6 KrishnaswamiCAS
```

The six atomic topics correspond to `notes/concurrent/ra/cas.md`
at this revision. The audit follows private proof bodies and permits
only `propext`, `Classical.choice` and `Quot.sound`.
