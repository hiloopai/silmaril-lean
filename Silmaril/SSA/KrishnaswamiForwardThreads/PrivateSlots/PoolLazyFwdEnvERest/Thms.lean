module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdEnvERest.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdEnvERest

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdEnvERest.lean
   Revision 3d458426bf8193e9c250397f91c85c21fafa2091. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V3d458426.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- The environment case follows from the two remaining cases with an occupied rest. -/
theorem fwdEnvERestOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hQ : FeeAfterQuietOk M sem E fz own G Rs F τz d Jr)
    (hN : FeeAfterNodeOk M sem E fz own G Rs F τz d Jr) :
    FwdEnvERestOk M sem E fz own G Rs F τz d Jr :=
  proof_fwdEnvERestOk E fz own G Rs F τz d Jr hQ hN

end

end SSA.V3d458426.SC.Pool
