module

public import Silmaril.SSA.KrishnaswamiCAS.RA.SafetyRel.Defs
import Silmaril.Proofs.SSA.KrishnaswamiCAS.RA.SafetyRel

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyRel.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem]

variable {R : RAV.Over I.Mt Mem} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}

theorem raPart_ret : (raPart R T).Ret :=
  proof_raPart_ret

theorem raPart_cons : (raPart R T).Cons := fun hP h =>
  RAV.RSafeD.conseq h (R.upQ_mono (fun _ y ⟨O, hy⟩ => ⟨O, hP y.1 hy⟩)) fun _ => subset_rfl

/-- The frame law.  The RA part is split over the SC split of its erasure, and the frame is kept as
an assertion that grows with the view: a part with the erasure of the frame, for which the view is
current. -/
theorem raPart_frame : (raPart R T).Frame :=
  proof_raPart_frame

end Ref

end SSA
