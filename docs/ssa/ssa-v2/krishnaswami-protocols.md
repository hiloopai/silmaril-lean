# Neel Krishnaswami’s SSA calculus at 1e57f9a6

**Neel Krishnaswami** wrote *ssa-v2* and its proofs. Silmaril publishes
them with his permission. See the [notice](../../../NOTICES/KrishnaswamiSSA/README.md)
for attribution, third-party sources and the original revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. Silmaril adapted the proof
layout and imports to its [toolchain](../../../lean-toolchain) and added
the compatibility proofs and clients identified below.

Import [`Silmaril.SSA.KrishnaswamiProtocols.Thms`](../../../Silmaril/SSA/KrishnaswamiProtocols/Thms.lean)
for all 682 topics at `1e57f9a6d08ccf249e943f48566cb0243248574f`
(16 December 2026). The [earlier CAS and test-and-set lock rules](krishnaswami-cas.md)
and historical imports retain their meanings. The separate
[CAS counter and lock addendum at `23870e57`](krishnaswami-cas-use.md)
extends the concrete model.

- [Two checked lock programs](#two-checked-lock-programs)
- [Atomic allocation and proof reuse](#atomic-allocation-and-proof-reuse)
- [Models and interpretation](#models-and-interpretation)
- [Revision and name tables](#revision-and-name-tables) and [checks](#checks)

## Two checked lock programs

The [concrete model](../../../Silmaril/SSA/KrishnaswamiProtocols/RA/Atomic/Inst/Thms.lean)
in `lean/SSA/RA/Atomic/Inst.lean` gives meanings to the lock family,
a bit cell and fractional lock tokens. In `SSA.RAV.Atomic`, `flipSem`
instantiates the abstract lock protocol. The statements apply to the
release/acquire pool running the tree after `Tree.forget`, from any
initial memory and view, over an infinite name type with decidable equality.

| Program | Triple and observable guarantee |
| --- | --- |
| [LockUse](../../../Silmaril/SSA/KrishnaswamiProtocols/RA/Atomic/LockUse/Thms.lean) | One thread writes and reads in successive critical sections. `FlipSem.lockUse_triple` constrains the result and leaves the token allocated. `lockUse_not_faults` rules out faults. `lockUse_exits_bit` bounds every returned value to 0 or 1. |
| [Flip](../../../Silmaril/SSA/KrishnaswamiProtocols/RA/Atomic/Flip/Thms.lean) | Two children write 0 and 1 under the lock. The parent joins both, reads, unshares and frees the cells. `FlipSem.flipAt_triple` includes the empty owned resource in the postcondition. `flipAt_not_faults` and `flipAt_exits_bit` give the two pool guarantees. |

These are **partial correctness** results. They imply neither termination
nor that both values occur. The exit proof finds a representative of the
same nominal outcome with the postcondition. `bit_of_res` transfers the
numeric result to the observed exit because permutations fix numbers.

```lean
module

import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Inst.Thms

open SSA RAV RAV.Atomic

example (m : Mem ℕ) (V : RA.View ℕ) :
    ¬ RPoolFaults (Atomic.mach ℕ)
      (St.init (Tree.forget (lockUse (𝔸 := ℕ) (IFml ℕ))), Views.init V) m :=
  lockUse_not_faults m V
```

The [atomic clients](../../../tests/ssa/krishnaswami/Protocols.lean)
also rule out an exit returning 2, instantiate name forgetting, allocate
a lock with no initial family-support premise and reuse a framed triple.

## Atomic allocation and proof reuse

In `notes/concurrent/ra/cas.md` §§3.4, 5 and 7, the order of
quantifiers matters. In the earlier `allocAtHolds599`, one precise
family `Q` and resource split serve every fresh location and positive
timestamp. The known names `D` must already contain `supp Q`.
In [`Protocols.allocAtHolds`](../../../Silmaril/SSA/KrishnaswamiProtocols/RA/Atomic/Clauses/Defs.lean),
for **each** location `l ∉ D` and timestamp `t > 0` there is such a
family and split. The continuation knows `insert l (D ∪ supp Q)`.

The changed judgments are `Protocols.ASafe`, `Protocols.ATriple` and
`Protocols.AGood` inside `SSA.RAV.Atomic`. The machine and the CAS,
exchange and unshare clauses are shared. The revised allocation triple
for a specified family still needs precision, view monotonicity and
support of the initial value. `LockFam.newlock_protocol` uses the
numeric initial value. Neither rule needs advance knowledge of the family.

Silmaril’s [compatibility proofs](../../../Silmaril/SSA/KrishnaswamiProtocols/Compatibility/Allocation/Thms.lean)
use the earlier family at every location and reduce `D ∪ supp Q` to `D`.
Coinduction gives `Protocols.ASafe.of_fixed` and then
`Protocols.ATriple.of_fixed`. They take an earlier proof as is, with
the same tree and assertions. This is a one-way implication.

| Source under `lean/SSA/RA/` | What to use |
| --- | --- |
| [SafeNames](../../../Silmaril/SSA/KrishnaswamiProtocols/RA/SafeNames/Thms.lean), [Atomic/SafeNames](../../../Silmaril/SSA/KrishnaswamiProtocols/RA/Atomic/SafeNames/Thms.lean) | `RAV.RSafeDF.{smul_map,names_map,forget_map}` act on one unfolding. The new base coinductions have suffix `_via_map`. The generic `RAV.RSafeX` laws take the corresponding clause-family properties. |
| [Atomic/ClausesNames](../../../Silmaril/SSA/KrishnaswamiProtocols/RA/Atomic/ClausesNames/Thms.lean) | `Protocols.ASafe.forget_names` drops excess names when the tree, view, part and both final sets are supported by the retained names and the meaning and application are equivariant. The new posts track support. |
| [Atomic/Rules](../../../Silmaril/SSA/KrishnaswamiProtocols/RA/Atomic/Rules/Thms.lean), [Atomic/Lock](../../../Silmaril/SSA/KrishnaswamiProtocols/RA/Atomic/Lock/Thms.lean) | `Protocols.ATriple.cas` has separate success and failure branches. `LockFam.unlock_excl` uses exclusivity of the protected resource to rule out unlocking a free lock. |
| [Atomic/TripleThread](../../../Silmaril/SSA/KrishnaswamiProtocols/RA/Atomic/TripleThread/Thms.lean) | `AThread.stop` and `bind` certify a child. `Protocols.ATriple.fork` needs support, a precise transfer assertion, the child proof and a continuation for each handle. `join` needs the handle, its known name and view monotonicity. |
| [Atomic/WorldStep](../../../Silmaril/SSA/KrishnaswamiProtocols/RA/Atomic/WorldStep/Thms.lean), [Atomic/WorldAt](../../../Silmaril/SSA/KrishnaswamiProtocols/RA/Atomic/WorldAt/Thms.lean) | `RAV.Good.exits` and `Protocols.AGood.exits` propagate a growing postcondition along pool exits. `aSafe_exits` starts from a supported whole resource split into owned and framed parts with empty atomic, handle and lock maps. |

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

## Revision and name tables

Fifteen commits separate this cut from `bed92cca65c5cd18f093585f182c6932944f0ddc`,
which added the six CAS and lock topics after `e2daad67`.
The Git trees at this cut are `821785e04716d86cf02a6ec233e5cd948d5efe7a`
for `lean/` and `3e5ccb31adcdafe22a0b302b8a5941b300a4058c` for `notes/`.

- Apply [delta-protocols.tsv](delta-protocols.tsv) after the
  [CAS tables](krishnaswami-cas.md#revision-and-name-tables).
  It covers 46 changed paths, including nine notes, and one unchanged
  file whose header now uses the revised safety judgment. A deletion
  removes a path from the source index only.
- Overlay [protocols-names.tsv](protocols-names.tsv) on the earlier name
  tables. Apply the longest matching component prefix once. Of the 324
  newly named public declarations, 42 move from `Std` to `Ref`. The
  [assertion header](../../../Silmaril/SSA/KrishnaswamiProtocols/Conc/AssnLaws/Thms.lean)
  exports their existing constants under `SSA.Marked.Ref`, including
  `star_comm` and `CDerOn.forkObs`, without registering duplicate instances.
- Of the names common to both cuts, 46 select revised implementations.
  The [thread signature](../../../Silmaril/SSA/KrishnaswamiProtocols/Sig/ThrSig/Thms.lean)
  exports `Sig.addOps`. Silmaril’s `Sig.ext_eq_addOps` explains why the
  earlier syntax lifts need no casts.

## Checks

```sh
lake build --wfail +Silmaril.SSA.KrishnaswamiProtocols.Thms
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiProtocols.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/Protocols.lean
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/ProtocolModels.lean
lake env lean -DwarningAsError=true -DautoImplicit=false --run tests/ssa/krishnaswami/ClosureAudit.lean 692 \
  KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked Krishnaswami599 \
  Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
```

The [transitive audit](../../../tests/ssa/krishnaswami/ClosureAudit.lean)
includes ten historical topics and the proof modules. Only `propext`,
`Classical.choice` and `Quot.sound` occur.

The comparison against the Lean 4.34.0 build matched 18,848 public
source-associated types, including 11,437 explicit theorems, and 2,786
definition values. After name translation, 915 types and 300 values
needed definitional equality in the destination kernel. The rest matched
structurally. This checks the interface and values, excluding proof-term
identity, private names and compiler-generated helper equivalence.
