# Neel Krishnaswami’s SSA models at 1e57f9a6

**Neel Krishnaswami** wrote *ssa-v2* and the proofs below. Silmaril publishes
them with his permission. See the [notice and original pin](../../../NOTICES/KrishnaswamiSSA/README.md)
for attribution and third-party sources. Silmaril adapted the imports and
proof layout to its [toolchain](../../../lean-toolchain) and supplied the clients.

This supplement adds seven model topics from
`1e57f9a6d08ccf249e943f48566cb0243248574f` to the
[bed92cca development](krishnaswami-cas.md). The earlier APIs retain their meanings.
The atomic rules in this first supplement are still those of bed92cca.

## Models and interpretation

Source paths in this table are relative to `lean/SSA/`. The identifiers are
in `SSA`. The motivating questions are in `notes/concurrent/bridge.md` §§2.1 and 2.3.

| Source | Construction and scope |
| --- | --- |
| [Dom/ContStrong.lean](../../../Silmaril/SSA/KrishnaswamiProtocols/Dom/ContStrong/Thms.lean) | `ContMonad.toStrongElgotMonad` equips an ω-continuous monad on types with strength and iteration. `dg` uses the least fixed point with a singleton parameter. `dg_str` derives strength from naturality and uniformity. |
| [Seg/NomCat.lean](../../../Silmaril/SSA/KrishnaswamiProtocols/Seg/NomCat/Thms.lean) | `NomCat` has nominal sets as objects and equivariant functions as arrows. `distributive` supplies sums in every context. |
| [Seg/ElgotFreyd.lean](../../../Silmaril/SSA/KrishnaswamiProtocols/Seg/ElgotFreyd/Thms.lean) | `ElgotMonad.toElgotFreyd` uses admissible Kleisli maps for computations over `NomCat`. `dagger_str` proves strength. `toIndexed` gives an indexed model. |
| [Cat/FreydMap.lean](../../../Silmaril/SSA/KrishnaswamiProtocols/Cat/FreydMap/Thms.lean) | `Freyd.Map.toIndexed_iter` transfers preservation of dagger to preservation of iteration in a context. Both models share the value category. |
| [Seg/ElgotFreydMap.lean](../../../Silmaril/SSA/KrishnaswamiProtocols/Seg/ElgotFreydMap/Thms.lean) | `ElgotMonad.Hom.toIndexedMap_iter` discharges the iteration premise for a morphism of nominal Elgot monads. |
| [Model/TransportMap.lean](../../../Silmaril/SSA/KrishnaswamiProtocols/Model/TransportMap/Thms.lean) | `Interp.along_interpP` preserves pure interpretation. `along_interp` and `along_interpL` also require preservation of iteration. |
| [Sig/AlongHom.lean](../../../Silmaril/SSA/KrishnaswamiProtocols/Sig/AlongHom/Thms.lean) | `Interp.alongHom_interp` and `alongHom_interpL` specialize transport to monad morphisms. `Machine.seg_interpL` requires equivariance, no invention of names, the resource support law `W1` and a named environment. |

The interpretation keeps base types and pure instructions and maps the
effectful instructions. Context objects are computed recursively, so the
transport equations use heterogeneous equality. They require no inverse
map and imply no reflection of equations.

```lean
module

import Silmaril.SSA.KrishnaswamiProtocols.Sig.AlongHom.Thms

open SSA

example {𝔸 : Type} [DecidableEq 𝔸] {M N : ElgotMonad.{0, 0, 0} 𝔸}
    {S : Sig} (I : Interp S M.toIndexed) (F : M.Hom N)
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (r : LTm S Γ L P) :
    HEq ((I.alongHom F).interpL r) (I.alongL F.toIndexedMap P (I.interpL r)) :=
  I.alongHom_interpL F r
```

The [model clients](../../../tests/ssa/krishnaswami/ProtocolModels.lean)
instantiate this result with the machine’s segment map and with
`Machine.toRes`, the quotient of thread trees by machine bisimilarity.

## Checks

```sh
lake build --wfail +Silmaril.SSA.KrishnaswamiProtocols.Thms
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiProtocols.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/ProtocolModels.lean
lake env lean -DwarningAsError=true -DautoImplicit=false --run tests/ssa/krishnaswami/ClosureAudit.lean 685 \
  KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked Krishnaswami599 \
  Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
```
