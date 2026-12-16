module

public import Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Model

public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs

open _root_.SSA Ref SepAlg AssertionCompleteness

variable {Γ : Ctx sig} {φ : Fx}

private noncomputable abbrev J (Γ : Ctx sig) (φ : Fx) : LTyR model Γ Exit := .arr .unit .top φ

private theorem active_typed (h : Fx.detNb.le φ) (P : Assn model Γ) :
    Der (specs model) effects (.reg .part (J Γ φ) (realize model active) P φ) := by
  let L := J Γ φ
  let S := (specs model).sp .tick
  have back : Der (specs model) effects (.reg .part (LTyR.prod L L).wk.wk
      (.app (.snd .stoup) .unit) ((S.postAt .unit .unit).star Assn.top.wk)
      (effects.wk (A := .unit) (Γ := .unit :: Γ) φ)) :=
    (Der.app (.snd .stoup) .unit (Fx.le_refl φ)).conseq (fun _ _ _ => trivial)
  have step := Der.op (𝓔 := effects) (Sg := specs model)
    (L := (LTyR.prod L L).wk) (f := .tick) (F := .top) (ε := φ) .unit .unit back
  have body : Der (specs model) effects (.lab .part (.prod L L) (realize model round) L) := by
    apply Der.lam (𝓔 := effects) (ε := φ)
    apply Der.subEffectReg (step.conseq (fun _ w _ => ⟨w, emp, trivial, trivial, join_emp w⟩))
    exact Fx.le_iff.mpr (fun _ q => Fx.has_both.mpr ⟨h.has q, q⟩)
  exact (Der.app (.fix .stoup body) .unit (Fx.le_refl φ)).conseq (fun _ _ _ => trivial)

private theorem silent_typed (P : Assn model Γ) :
    Der (specs model) effects (.reg .part (J Γ φ) (realize model ActiveLoop.silent) P φ) :=
  (Der.app (P := .top) (.fix .stoup (.snd .stoup)) .unit (Fx.le_refl φ)).conseq (fun _ _ _ => trivial)

private theorem test_typed {r : Reg sig (.unit :: Γ) Exit}
    (right : ∀ Q, Der (specs model) effects (.reg .part (J (.unit :: Γ) φ) (realize model r) Q φ))
    (P : Assn model Γ) :
    Der (specs model) effects (.reg .part (J Γ φ) (realize model (tested r)) P φ) := by
  apply Der.subEffectReg (ε := Fx.both φ φ)
  · apply Der.case (𝓔 := effects) (ε := φ) (ε' := φ)
    · exact (Der.app .stoup .unit (Fx.le_refl φ)).conseq (fun _ _ _ => trivial)
    · exact right _
  · exact Fx.le_iff.mpr (fun _ q => Fx.has_both.mpr ⟨q, q⟩)

theorem typings (h : Fx.detNb.le φ) (P : Assn model Γ) :
    Der (specs model) effects (.reg .part (.arr .unit .top φ) (realize model (tested active)) P φ) ∧
    Der (specs model) effects (.reg .part (.arr .unit .top φ) (realize model (tested ActiveLoop.silent)) P φ) :=
  ⟨test_typed (active_typed h) P, test_typed silent_typed P⟩

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs
