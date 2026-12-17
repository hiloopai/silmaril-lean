module

import Silmaril.SSA.KrishnaswamiForwardS4.Thms

/-! Compare Neel Krishnaswami’s forward statements in ssa-v2 through 85664de6.
The comparisons are independent. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V79f482db.SC.Pool.Clients

open _root_.SSA.Pool Nom SepAlg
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

/-- The two entry obligations have the same premises. This proof of
the earlier one uses the new entry theorem and forgets the extra facts. -/
theorem earlierEntry : SSA.Ve4af7af9.SC.Pool.FwdStartOk M sem E own G Rs F τz d := by
  intro D σr σ g o sn pool tbl start known lib tk perm fit real
  exact Comparison.earlierState
    (fwdStartOk E own G Rs F τz d D σr σ g o sn pool tbl start known lib tk perm fit real)

variable {fz : Z → Y} {Jr : Zr → Part 𝔸 W Fml → Prop}

/-- The three-case theorem has the indexed conclusion. It does not
directly inhabit the earlier type. -/
theorem indexedMove
    (e : SSA.V85664de6.SC.Pool.FwdMoveEnvOk M sem E fz own G Rs F τz d Jr)
    (t : SSA.V85664de6.SC.Pool.FwdMoveThrOk M sem E fz own G Rs F τz d Jr)
    (c : SSA.V85664de6.SC.Pool.FwdMoveContOk M sem E fz own G Rs F τz d Jr) :
    SSA.V85664de6.SC.Pool.FwdMoveOk M sem E fz own G Rs F τz d Jr := by
  have moves := SSA.V85664de6.SC.Pool.fwdMoveOk_of e t c
  fail_if_success have _ : FwdMoveOk M sem E fz own G Rs F τz d Jr := moves
  exact moves

end SSA.V79f482db.SC.Pool.Clients
