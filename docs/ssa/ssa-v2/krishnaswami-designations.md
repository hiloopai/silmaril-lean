# Neel Krishnaswami’s signature designations

**Neel Krishnaswami** wrote *ssa-v2* and the proofs at
`311db28ddf11fee11b2e8cc2f9234134fc68839f`. Silmaril publishes
them with his permission. The [notice](../../../NOTICES/KrishnaswamiSSA/README.md)
records the original pin `80df7eaef18731316a51ccf036a32b6eb662b033`
and third-party credits. Silmaril added the conversions and clients.
For the later names and memory records, see
[run refinement and RA erasure](krishnaswami-erasure.md).

## Which names does a model need?

Two interpretations can now refer to the **same** choice action and
location type by sharing a base designation. Neither needs to choose
thread names. The thread interpretation separately supplies the name
injections and retractions for its chosen thread and lock types.

| At this pin | Public API | What it fixes |
| --- | --- | --- |
| `Sig.Des` | [`SSA.Sig.BaseDes`](../../../Silmaril/SSA/KrishnaswamiDesignations/Sig/Des/Thms.lean) | `flip`, `loc` |
| `Sig.ThrDes` | `SSA.Sig.ThrDes` | `tid`, `lck`. No disjointness premise |
| `Ref.Interpretation`, `Ref.Model` | [`SSA.Designated.Ref`](../../../Silmaril/SSA/KrishnaswamiDesignations/Ref/Model/Defs.lean) | Base designation `D`. A model also gives a machine with the specified two outcomes of `flip` |
| `Ref.ThrModel` | [`SSA.Designated.Ref.ThrModel I N`](../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/Model/Defs.lean) | Interpretation `I`, thread designation `N` and meaning of formulas |
| `ETm`, `ESig` | [`SSA.Designated`](../../../Silmaril/SSA/KrishnaswamiDesignations/Sig/EEqv/Defs.lean) | Erased terms carry `N`. An extended signature carries both designations and its region axioms |

The [earlier release](krishnaswami-run-safety.md) still exports the
four-field `SSA.Sig.Des` and the calculus in `SSA.Guarded`.
[Silmaril’s conversions](../../../Silmaril/SSA/KrishnaswamiDesignations/Compatibility/Thms.lean)
have inverses. Use `Sig.Des.splitEquiv S` for the pair of designations.
For a guarded interpretation, model or thread model, `indexEquiv` returns
a dependent pair of its own designation and the record indexed by that
designation. Both round trips reduce to the identity. These conversions
preserve the observation policy, machine, name maps and formula semantics.
They do not transport a derivation to an arbitrarily chosen designation.
For an application using the earlier records directly, see the
[guarded derivation of atomic pool safety](comparisons/mixed-derivations.md).

## Transport an erased term

The shared label syntax enters the indexed erased calculus via
`SSA.LTm.toDesignated`. Transport along a signature map commutes with
this inclusion.

```lean
module

import Silmaril.SSA.KrishnaswamiDesignations.Sig.LTmMap.Thms

namespace SSA.Designated

example {S S' : Sig} (h : Sig.Hom S S') (N : S.ThrDes) {Γ : Ctx S}
    {L : S.LTy} {P : S.CTy} (u : LTm S Γ L P) :
    (u.map h).toDesignated (h.thr N) = (u.toDesignated N).map h :=
  LTm.toE_map h N u

end SSA.Designated
```

The [checked client](../../../tests/ssa/krishnaswami/Designations.lean)
also exercises the conversions and two limits of the theory.

- [`LEqv.toE_iff`](../../../Silmaril/SSA/KrishnaswamiDesignations/Sig/Conserv/Thms.lean)
  reflects label equality with **empty extra erased axioms**. The
  [composition laws](../../../Silmaril/SSA/KrishnaswamiDesignations/Sig/Functor/Thms.lean)
  use heterogeneous equality because contexts and types also move.
- [`CDerOn.reg_validRuns`](../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/SoundRuns/Thms.lean)
  still requires equivariance, no invention, W1, locality, valid
  specifications and effect generators. The client disables read-only
  invariance at both flags and both typing-side effect equality rules.
  Merely sharing the indices does not establish those premises.
  For the separate question of which thread equations preserve deadlock,
  see the [SC thread axioms](comparisons/thread-axioms.md).

## Scope and checks

The two commits after `1df3cb17` differ in scope. `c729ccf`
implements B3′ in 175 Lean files. `311db28d` adds the B4b proposal
in `notes/concurrent/signature-proposal.md` with the same Lean tree.
No B4b theorem is attributed to this cut.

The [path table](delta-designations.tsv) gives changed paths and SHA-256
hashes. It also lists unchanged files whose public import changed through
a dependency. The Lean tree is `019ae7790a1a00ae171e952282940f9090e1b80b`,
the notes tree `d37276dafa547b927dd8320965a0698e83bff08f`.
Apply the longest component prefix in the
[name table](designations-names.tsv) first. For other declarations use the
[preceding lookup](krishnaswami-run-safety.md#reproduction).

The [umbrella](../../../Silmaril/SSA/KrishnaswamiDesignations/Thms.lean)
exports all four layers. The comparison covers 741 imports,
19,829 public types (12,105 explicit theorems) and 2,962 non-proof values.
It checks structure or kernel definitional equality after the name mapping.
It excludes proof-term identity and generated helper equivalence.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.KrishnaswamiDesignations.Thms'
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiDesignations.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/Designations.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 746 \
  KrishnaswamiDesignations KrishnaswamiRunSafety KrishnaswamiGuarded KrishnaswamiSyntax KrishnaswamiPoolLaws \
  KrishnaswamiRuns KrishnaswamiValidity KrishnaswamiBridge KrishnaswamiMessage \
  KrishnaswamiCASUse KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked \
  Krishnaswami599 Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 KrishnaswamiRevised \
  KrishnaswamiExtensions Krishnaswami
```
