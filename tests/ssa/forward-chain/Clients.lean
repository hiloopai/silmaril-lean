module

import Silmaril.SSA.KrishnaswamiForwardChain.Thms

/-! Version-sensitive clients for Neel Krishnaswami's seventeenth
pass. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.Vc44d1a9d.SC.Pool.Clients

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {𝔸 W Fml X : Type u} {S : ActSig.{u}} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {own : W → Finset 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-- The conditional theorem has the *original* chain conclusion. The
earlier single-receipt result does not have this type. -/
theorem givenChain (pe : SSA.Veacde6ef.SC.Pool.PEOkKn (X := X) M sem own) :
    SSA.V79f482db.SC.Pool.GivenChainOk (X := X) M sem Sp own := by
  fail_if_success exact SSA.Veacde6ef.SC.Pool.givenTakenOk_of pe
  exact SSA.V12a1dcfa.SC.Pool.givenChainOk_of pe

variable {Y Z Zr : Type u} [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {G : Finset 𝔸} {F : E.Q → Prop}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
  {fz : Z → Y} {Jr : Zr → Part 𝔸 W Fml → Prop}

/-- The revised split uses the real rest pool before and after the move. -/
theorem phaseMove (e : FwdMoveEnvOk M sem E fz own G Rs F τz d Jr)
    (t : FwdMoveThrOk M sem E fz own G Rs F τz d Jr)
    (c : FwdMoveContOk M sem E fz own G Rs F τz d Jr) :
    FwdMoveOk M sem E fz own G Rs F τz d Jr := by
  have moves := fwdMoveOk_of e t c
  fail_if_success have _ : SSA.Ve0e5f17e.SC.Pool.FwdMoveOk M sem E fz own G Rs F τz d Jr := moves
  exact moves

end SSA.Vc44d1a9d.SC.Pool.Clients
