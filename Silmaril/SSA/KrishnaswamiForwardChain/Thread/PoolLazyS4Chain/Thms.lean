module

public import Silmaril.SSA.KrishnaswamiForwardChain.Thread.PoolLazyS4ChainLem.Thms
import Silmaril.Proofs.SSA.KrishnaswamiForwardChain.Thread.PoolLazyS4Chain

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyS4Chain.lean
   Revision 12a1dcfa25edb35efda91b7370db4d45d2fa11b1. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V12a1dcfa.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.V710257e1.SC.Pool
open _root_.SSA.Vc314fd3e.SC.Pool hiding FwdAt CopyKept FwdStartOk FwdStepOk FwdMoveOk
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open _root_.SSA.V79f482db.SC.Pool hiding FwdAt FwdStepOk FwdStartOk
open scoped Pointwise ProdAlg
open _root_.SSA.Veacde6ef.SC.Pool
open _root_.SSA.SC.Pool.Script (Mv)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {own : W → Finset 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-- **`GivenChainOk` from (PE) with `u` known.** -/
theorem givenChainOk_of (hK : PEOkKn (X := X) M sem own) : GivenChainOk (X := X) M sem Sp own :=
  proof_givenChainOk_of hK

end

end SSA.V12a1dcfa.SC.Pool
