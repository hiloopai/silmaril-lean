module

public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrRelB.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrRelB

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrRelB.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V13afee2b.SC.Pool (FtrDirty ftrN ftrPart)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **(S3), a `release` by a thread of the rest answered in the own table**: of an entry that the rest
made (`LzThr.own`, plain), or of a lock that the own table has not with a part that is not clean
(`LzThr.own` with `deferRel`: the copy is put held, then released). -/
theorem ftr_own_ok (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtrCaseOk M sem E fz own G Rs F τz d Jr fun θ pre x ℓ r =>
      ftrN θ pre ℓ ∈ x.priv ∨ (ftrN θ pre ℓ ∉ x.priv ∧ x.pool.lk.val (ftrN θ pre ℓ) = none ∧
        FtrDirty x (ftrN θ pre ℓ) (ftrPart θ pre r)) :=
  proof_ftr_own_ok E fz own G Rs F τz d Jr

end

end SSA.Vf590ad4c.SC.Pool
