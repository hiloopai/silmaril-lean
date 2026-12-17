module

public import Silmaril.SSA.CASChoiceTyping.Publish.Defs

public section
namespace SSA.CASChoiceTyping.Proofs
open Nom SepAlg CASChoice Designated.RAV.Atomic RAV.Atomic
open Designated.Ref (CTm CAx CAssn OpSpec FmlIn obsAny handle subst_sat Interpretation)
open RunOrder.Ref (CDerOn)
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] (P : Pure A)
noncomputable section

local macro "ok" : term => `((⟨by decide, by decide, by decide⟩ : Ref.CRuleD16.NoRoInv _))

variable (Ax : CAx (tested A).threads) (F : CAssn (tested A).threads [])

theorem publish_der :
    RunOrder.Ref.CCtxDer (specs (tested A)) (effects (tested A)) Ax (fun _ => Ref.CRuleD16.NoRoInv)
      (.arr (.sum .unit .unit) F.wk Fx.none) F
      (.reg (.arr (.sum .unit .unit) (kept F).wk Fx.one) (publish A) F) := by
  refine .sletRegR ?_ .hole
  refine CDerOn.lam (𝓔 := effects (tested A)) (ε := Fx.none) ok .part ?_
  refine CDerOn.subEffectReg ok .part (CDerOn.conseq ok .part
    (CDerOn.op (Sg := specs (tested A)) (𝓔 := effects (tested A)) (f := .inl .alloc)
      (ξ := Comp.nil.c) (F := F.wk) (F' := F.wk.wk) (ε := Fx.one)
      ok .part ⟨fun _ => .unit, fun _ _ => rfl⟩ (testedNum 0) .unit (fun _ => trivial) ?_ ?_)
    (fun _ q h => ⟨emp, q, ⟨⟨rfl, rfl⟩, rfl, rfl⟩, h, join_comm (join_emp q)⟩)) (Fx.le_none _)
  · rintro γ q ⟨s, t, hs, ht, hj⟩
    exact ⟨t, s, ht, hs, join_comm hj⟩
  · refine CDerOn.conseq ok .part (CDerOn.app (ξ := Comp.nil.c.c) ok .part
      (CDerOn.stoup ok .part) (.var (.s .z)) (Fx.le_refl _)) ?_
    rintro γ q ⟨s, t, ⟨⟨hh, hc⟩, ht, ho⟩, hf, hj⟩
    refine (congrArg (q ∈ ·) (subst_sat (T := (tested A).threads) _ _ γ)).mpr ?_
    refine ⟨γ.2, s, t, ⟨Prod.ext (Prod.ext ?_ hc) ht, ho⟩, hf, hj⟩
    change s.1.1.1 = Heap.single (𝔸 := A) γ.2 ((tested A).interp.val (testedNum 0) γ.1) at hh
    simp only [testedNum, Interpretation.val] at hh
    exact hh

end
end SSA.CASChoiceTyping.Proofs
