module

public import Silmaril.SSA.KrishnaswamiLocalEnds.Thread.PoolStartPart.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStartedTotal.Thread.PoolStartPart

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Thread/PoolStartPart.lean` at `5f8fd950`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[version guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-total.md).
-/

public section

universe u

namespace SSA.V5f8fd950.SC.Pool

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}

/-- Each live thread of a known fitting pool has a start at any requested reservation. -/
theorem HasStart.of_thr {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {σ : Cfg 𝔸 S W Fml X}
    {q : E.Q} {D₀ D₁ : Finset 𝔸} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    (hK : Known E D₁ σ q) (hfit : Fits sem σ (E.part q)) (ht : σ.pool.val t = some (c, p)) :
    HasStart S X sem D₀ p :=
  HasStart.proof_of_thr hK hfit ht

end SSA.V5f8fd950.SC.Pool
