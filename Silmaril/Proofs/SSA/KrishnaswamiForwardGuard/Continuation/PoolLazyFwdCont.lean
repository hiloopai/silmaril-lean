module

public import Silmaril.SSA.KrishnaswamiForwardGuard.Continuation.PoolLazyFwdContStart.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdCont.lean
   Revision 4e6bef02fc7818ad1ba39a0316a1411f8fb6bed8. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V4e6bef02.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.V710257e1.SC.Pool
open _root_.SSA.Vc314fd3e.SC.Pool hiding FwdAt CopyKept FwdStartOk FwdStepOk FwdMoveOk
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open _root_.SSA.V79f482db.SC.Pool hiding FwdAt FwdStepOk FwdStartOk
open scoped Pointwise ProdAlg
open _root_.SSA.Vc44d1a9d.SC.Pool (FwdAt FwdMoveTo FwdStepOk FwdMoveThrOk FwdMoveContOk)

theorem proof_fwdCont_back_empty {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Zr : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Zr]
    {σr σr' : Cfg 𝔸 S W Fml Zr} {g g' : Part 𝔸 W Fml} {s : 𝔸} {zz : Zr}
    {rp : Part 𝔸 W Fml} {ot : Option Fml} (hout : σr.out = FMap.empty)
    (hMv : Move sem σr g (.cont s zz rp ot) σr' g') : False := by
  generalize hlb : (MvLbl.cont s zz rp ot : MvLbl 𝔸 W Fml Zr) = lb at hMv
  cases hMv with
  | quiet => cases hlb
  | node => cases hlb
  | cont hos _ _ =>
    cases hlb
    rw [hout, FMap.val_empty] at hos
    cases hos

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
  · exact (proof_fwdCont_back_empty hout hMv).elim

end

end SSA.V4e6bef02.SC.Pool
