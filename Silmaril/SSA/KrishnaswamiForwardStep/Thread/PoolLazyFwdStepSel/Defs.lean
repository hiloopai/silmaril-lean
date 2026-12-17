module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepTbl.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepSel.lean
   Revision 15c66f83a0031b17f41e3aecef9629df9981d07f. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V15c66f83.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- The real table reads the lazy table at the thread `n`: the own table has no entry there, and `n` is
not parked. -/
def SelTh {Q : Type u} [MulAction (FinPerm 𝔸) Q] (ρ : FinPerm 𝔸) (Pc : Finset 𝔸)
    (x : LzSt 𝔸 S W Fml Y Q) (n : 𝔸) : Prop :=
  n ∉ (ρ • x.pool).th.dom ∧ ¬ (n ∈ Pc ∨ n ∈ x.park.2.1.dom)

end

end SSA.V15c66f83.SC.Pool
