module

public import Silmaril.SSA.KrishnaswamiForwardChain.Thread.PoolLazyS4Chain.Thms
public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPERun.Thms
import Silmaril.Proofs.SSA.KrishnaswamiForwardGuard.Thread.PoolLazyS4Chain

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyS4Chain.lean
   Revision 77bedd6d476ff1e4d0703cf224f424498ba00d88. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V77bedd6d.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.V710257e1.SC.Pool
open _root_.SSA.Vc314fd3e.SC.Pool hiding FwdAt CopyKept FwdStartOk FwdStepOk FwdMoveOk
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open _root_.SSA.V79f482db.SC.Pool hiding FwdAt FwdStepOk FwdStartOk
open scoped Pointwise ProdAlg
open _root_.SSA.V12a1dcfa.SC.Pool (givenChainOk_of)
open _root_.SSA.V2d0080c6.SC.Pool (peOkKn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {own : W → Finset 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-- **`GivenChainOk` holds**: (PE) with `u` known is a theorem (`peOkKn`, `PoolSidesPERun.lean`). -/
theorem givenChainOk : GivenChainOk (X := X) M sem Sp own :=
  proof_givenChainOk

end

end SSA.V77bedd6d.SC.Pool
