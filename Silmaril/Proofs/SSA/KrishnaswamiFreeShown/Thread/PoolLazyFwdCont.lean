module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyFwdContStart.Thms
public import Silmaril.SSA.KrishnaswamiForwardGuard.Continuation.PoolLazyFwdCont.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdCont.lean
   Revision e2a996fe3f3f08d3454da360d261b7ca5561746a. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Ve2a996fe.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open scoped Pointwise ProdAlg
open _root_.SSA.V4e6bef02.SC.Pool (fwdCont_back_empty)
open _root_.SSA.V4e6bef02.SC.Pool (resume_start_prod exists_fresh_pairs part_setThr_putTok slots_setThr_putTok supports_of_join supports_opt_of_val)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdMoveContOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸) (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop)
    (F : E.Q → Prop) (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y)
    (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdMoveContOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N s zz rp ot z l acc hat hfit hrs hacc hMv
  rcases hat.phase with hph | ⟨-, hout, -⟩
  · exact fwdContStart E fz own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N s zz rp ot z l acc
      hat hph hfit hrs hacc hMv
  · exact (fwdCont_back_empty hout hMv).elim

end

end SSA.Ve2a996fe.SC.Pool
