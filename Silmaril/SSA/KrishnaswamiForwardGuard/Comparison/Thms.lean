module

public import Silmaril.SSA.KrishnaswamiForwardGuard.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.KrishnaswamiForwardGuard.Continuation.PoolLazyFwdCont.Thms

/-! Independent applications of Neel Krishnaswami's guarded move split
and continuation theorem. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V77bedd6d.SC.Pool.Comparison

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc44d1a9d.SC.Pool (FwdMoveThrOk)
open scoped Pointwise ProdAlg

universe u

variable {𝔸 W Fml Y Z Zr : Type u} {S : ActSig.{u}} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸} {F : E.Q → Prop}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
  {fz : Z → Y} {Jr : Zr → Part 𝔸 W Fml → Prop}

/-- The old obligation covers more base moves. It suffices for the
one that tests disjointness from the liberal free set. -/
theorem restrictBase (old : SSA.Vc44d1a9d.SC.Pool.FwdMoveEnvOk M sem E fz own G Rs F τz d Jr) :
    FwdMoveEnvOk M sem E fz own G Rs F τz d Jr :=
  fun h θ pre gh x D σ σ' q q' B N lb l₀ z l acc atR fit rel env mv fits fresh keep _ =>
    old h θ pre gh x D σ σ' q q' B N lb l₀ z l acc atR fit rel env mv fits fresh keep

/-- Supply the two remaining move cases. The continuation case is
Krishnaswami's theorem at 4e6bef02. -/
theorem move_of_env_thr (base : FwdMoveEnvOk M sem E fz own G Rs F τz d Jr)
    (rest : FwdMoveThrOk M sem E fz own G Rs F τz d Jr) :
    FwdMoveOk M sem E fz own G Rs F τz d Jr :=
  fwdMoveOk_of base rest (SSA.V4e6bef02.SC.Pool.fwdMoveContOk E fz own G Rs F τz d Jr)

end SSA.V77bedd6d.SC.Pool.Comparison
