module

public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolLazyFwd.Thms
import Silmaril.Proofs.SSA.KrishnaswamiUnifForward.Thread.PoolLazyFwdStart

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStart.lean
   Revision c314fd3e43d75001809225c02af0b151f555c373. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vc314fd3e.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr stripTok markHeld stripTok_smul stripTok_empty markHeld_empty)
open _root_.SSA.V710257e1.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **The first state of a stage is in the relation of (S3).** -/
theorem fwdStartOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸)
    (G : Finset 𝔸) (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) :
    FwdStartOk M sem E own G Rs F τz d :=
  proof_fwdStartOk E own G Rs F τz d

end

end SSA.Vc314fd3e.SC.Pool
