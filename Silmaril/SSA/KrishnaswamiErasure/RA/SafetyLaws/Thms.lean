module

public import Silmaril.SSA.KrishnaswamiDesignations.RA.SafetyLaws.Thms
public import Silmaril.SSA.KrishnaswamiErasure.RA.SafetyRel.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.SafeNames.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.SafeLoop.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyLaws.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {Mem : Type} [NomSepAlg 𝔸 Mem] {R : RAV.Over I.Mt Mem}
  {T : ThrModel I.toInterpretation 𝒩}

/-- **Sequencing.**  At an exit of the first tree the holding is known: the view is current for
the part (the lifted postcondition says so), and the names of the view and of the part are
known. -/
theorem raPart_seq_via_xPart : (raPart R T).Seq := by
  rw [raPart_eq_xPart]
  exact xPart_seq RAV.XFam.names_none

/-- **Forgetting names.** -/
theorem raPart_forget_via_xPart : (raPart R T).Forget := by
  rw [raPart_eq_xPart]
  exact xPart_forget R.equivariant RAV.XFam.equiv_none RAV.XFam.forget_none

/-- **The loop law**: `M` is an invariant of the body. -/
theorem raPart_loop_via_xPart : (raPart R T).Loop := by
  rw [raPart_eq_xPart]
  exact xPart_loop RAV.XFam.names_none

end Ref

end SSA.Designated
