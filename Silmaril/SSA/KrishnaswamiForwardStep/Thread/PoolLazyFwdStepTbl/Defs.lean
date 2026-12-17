module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepSkel.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepTbl.lean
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
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X X' : Type u}

variable {Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z]

/-- The real table reads the lazy table at the lock `m`: the own table has no entry there that is read,
and `m` is not parked. -/
def SelLk {Q : Type u} [MulAction (FinPerm 𝔸) Q] (ρ : FinPerm 𝔸) (Pc : Finset 𝔸)
    (x : LzSt 𝔸 S W Fml Y Q) (m : 𝔸) : Prop :=
  (∀ e, (ρ • x.pool).lk.val m = some e → ¬ (m ∈ x.priv ∨ e.2.isHeld = false)) ∧
    ((ρ • x.pool).lk.val m = none → ¬ (m ∈ Pc ∨ m ∈ x.park.2.2.1.dom))

end

end SSA.V15c66f83.SC.Pool
