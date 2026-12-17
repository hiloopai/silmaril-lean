module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Conc.DetOrder.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Std.DetConv.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Std.SoundRunsOrder.Thms

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Std/DetOrder.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9.
   See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/krishnaswami-det-order.md. -/

public section

namespace SSA.V4b3f8f5b.SC.Std

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Krishnaswami's standard instance of the choice rule, conditional on (C). -/
theorem detSoundOrder_std (hC : Pool.DetConv (model 𝔸).Mt (thr 𝔸).sem) :
    EqSemRuns.DetSoundOrder (poolEqRuns 𝔸) :=
  EqSemRuns.pool_detSoundOrder equivariantD16 noInventD16 Heap.w1 localActD16 not_blocked hC

/-- The standard soundness theorem with (C) supplying the determinacy rule. -/
theorem CDerOn.soundOrder_std_ofConv {R : Bool → CRuleD16 → Prop}
    (hC : Pool.DetConv (model 𝔸).Mt (thr 𝔸).sem)
    (hLaw : ∀ b, R b .law → EqSemRuns.SatOrder (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) b)
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    (hRoT : ∀ b, R b .roInv → Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)
    {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    Ref.CJudg.SemOrder (fun _ => poolEqRuns 𝔸) j :=
  CDerOn.soundOrder_std hLaw (fun _ _ => detSoundOrder_std hC) hU hRoT h

/-- Silmaril's unconditional instance of the revised choice rule on the SC heap. -/
theorem detSoundOrder : EqSemRuns.DetSoundOrder (poolEqRuns 𝔸) :=
  detSoundOrder_std Pool.DetConv.standard

end SSA.V4b3f8f5b.SC.Std
