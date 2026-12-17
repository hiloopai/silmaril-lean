module

public import Silmaril.SSA.KrishnaswamiStep2.RA.Typed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Typed.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.RAV

open Designated.SC
open Designated.SC.Std (thr model)
open Vff77e904.Ref (CEffAlg CJudg)
open _root_.SSA.RAV (overT)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Segment semantics at the standard SC model entails safety on its RA machine. -/
theorem rSafe_overT {𝓔 : CEffAlg (thr 𝔸)} {E : Bool → EqSem (thr 𝔸)}
    {Es : EffSem (model 𝔸)} {j : CJudg (thr 𝔸) 𝓔} (h : j.SemSeg E Es) :
    Vff77e904.Ref.CJudg.RSafe (overT 𝔸) j :=
  h.rSafe (overT 𝔸)

end SSA.V2cf150ea.RAV
