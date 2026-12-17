module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepLem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepHeap.lean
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

/-- **The clause `heap` of `FwdAt`** for the pools `σa` (real, renamed) and `σb` (lazy), with the
parts `ga` and `gb` shown. -/
def HeapRel (σa : Cfg 𝔸 S W Fml X) (ga : Part 𝔸 W Fml) (σb : Cfg 𝔸 S W Fml X')
    (gb : Part 𝔸 W Fml) : Prop :=
  ∀ A : Finset (Slot 𝔸), (∀ i ∈ A, σa.part ga i = σb.part gb i) →
    ∀ er el : Part 𝔸 W Fml,
    BigJoin (σa.part ga) ((σa.slots.filter fun i => slotTblEnv i) \ A) er →
    BigJoin (σb.part gb) ((σb.slots.filter fun i => slotTblEnv i) \ A) el →
    ∀ h z : W, Join h er.1 z → ∃ z', Join h el.1 z'

end

end SSA.V15c66f83.SC.Pool
