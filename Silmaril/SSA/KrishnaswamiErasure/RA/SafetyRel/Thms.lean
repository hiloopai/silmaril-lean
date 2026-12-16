module

public import Silmaril.SSA.KrishnaswamiDesignations.RA.SafetyRel.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.RA.Typed.Thms
public import Silmaril.SSA.Krishnaswami599.RA.SafeLaws.Thms
public import Silmaril.SSA.KrishnaswamiErasure.RA.SafetyX.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyNode.Thms
import Silmaril.Proofs.SSA.KrishnaswamiErasure.RA.SafetyRel

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyRel.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {Mem : Type} [NomSepAlg 𝔸 Mem]

variable {R : RAV.Over I.Mt Mem} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}

/-! ## The relation is the relation through the erasure, with no clause -/

/-- **The relation of step 1 is the relation through the erasure of the `Over`, with no clause**
(`xPart`, `RA/SafetyX.lean`): RA-safety with no clause is RA-safety (`rSafeX_none_iff`).  The laws
and the clauses of the thread nodes of `raPart` are those of `xPart`, along this equation. -/
theorem raPart_eq_xPart : raPart R T = xPart R.toErasure R.MR T (fun _ => none) :=
  proof_raPart_eq_xPart

/-! ## The laws that need no more than RA-safety has -/

theorem raPart_knMono_via_xPart : (raPart R T).KnMono := by
  rw [raPart_eq_xPart]
  exact xPart_knMono

theorem raPart_ret_via_xPart : (raPart R T).Ret := by
  rw [raPart_eq_xPart]
  exact xPart_ret

theorem raPart_cons_via_xPart : (raPart R T).Cons := by
  rw [raPart_eq_xPart]
  exact xPart_cons

/-- The frame law.  The RA part is split over the SC split of its erasure, and the frame is kept as
an assertion that grows with the view: a part with the erasure of the frame, for which the view is
current. -/
theorem raPart_frame_via_xPart : (raPart R T).Frame := by
  rw [raPart_eq_xPart]
  exact xPart_frame R.viewGrows

end Ref

end SSA.Designated
