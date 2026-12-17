module

public import Silmaril.SSA.KrishnaswamiUnifForward.Historical.PoolLazyFwd.Thms
public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolLazyFwdStart.Thms
import Silmaril.Proofs.SSA.KrishnaswamiUnifForward.Comparison

/-! Independent Silmaril comparison of Neel Krishnaswami’s two entry obligations in
`lean/SSA/SC/Thread/PoolLazyFwd.lean` at 9a240ab8 and c314fd3e. His corrected
entry theorem is in `PoolLazyFwdStart.lean`. See NOTICES/KrishnaswamiSSA and
docs/ssa/ssa-v2/krishnaswami-unif-forward.md. -/

public section

universe u

namespace SSA.Vc314fd3e.SC.Pool.Comparison

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V710257e1.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- The corrected entry theorem also suffices for the original entry obligation. -/
theorem originalStart (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop)
    (F : E.Q → Prop) (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) :
    SSA.V9a240ab8.SC.Pool.FwdStartOk M sem E own G Rs F τz d :=
  proof_originalStart E own G Rs F τz d

end

end SSA.Vc314fd3e.SC.Pool.Comparison
