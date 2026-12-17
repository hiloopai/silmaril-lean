module

public import Silmaril.SSA.CASChoiceTyping.Defs

public section
namespace SSA.CASChoiceTyping.Proofs
open Nom SepAlg CASChoice Designated.RAV.Atomic RAV.Atomic
open Designated.Ref (CTm CAx CAssn OpSpec FmlIn obsAny handle subst_sat Interpretation)
open RunOrder.Ref (CDerOn)
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] (P : Pure A)
noncomputable section

variable (Ax : CAx P.threads) (F : CAssn P.threads []) (φ : Fx)

local macro "ok" : term => `((⟨by decide, by decide, by decide⟩ : Ref.CRuleD16.NoRoInv _))

theorem primitive_der : Typed P Ax F φ (primitive P) := by
  unfold Typed primitive
  refine CDerOn.subEffectReg ok .part (CDerOn.conseq ok .part
    (CDerOn.op (Sg := specs P) (f := .inl .flip) (F := F) (F' := F.wk) (ε := Fx.none)
      ok .part ⟨fun _ => .unit, fun _ _ => rfl⟩ .unit .unit (fun _ => trivial) ?_ ?_)
    (fun _ q h => ⟨emp, q, ⟨⟨rfl, rfl⟩, rfl, rfl⟩, h, join_comm (join_emp q)⟩)) (Fx.le_none _)
  · rintro γ q ⟨s, t, hs, ht, hj⟩
    exact ⟨t, s, ht, hs, join_comm hj⟩
  · refine CDerOn.conseq ok .part (CDerOn.app (ξ := Comp.nil.c) ok .part
      (CDerOn.stoup ok .part) (.var .z) (Fx.le_none _)) ?_
    rintro γ q ⟨s, t, ⟨⟨hh, hc⟩, ht, ho⟩, hf, hj⟩
    obtain rfl : s = emp := Prod.ext (Prod.ext (Prod.ext hh hc) ht) ho
    rw [join_func hj (join_comm (join_emp t))]
    exact (congrArg (t ∈ ·) (subst_sat (T := P.threads) _ _ γ)).mpr hf

theorem pick_der (Ax : CAx (iThr A)) (F : CAssn (iThr A) []) (φ : Fx) :
    Typed (standard A) Ax F φ pick := by
  unfold Typed pick
  refine CDerOn.subEffectReg ok .part (CDerOn.conseq ok .part
    (CDerOn.op (Sg := specs (standard A)) (f := .inl .flip) (F := F) (F' := F.wk)
      (ε := Fx.both Fx.none Fx.none) ok .part ⟨fun _ => .unit, fun _ _ => rfl⟩
      .unit .unit (fun _ => trivial) ?_ ?_)
    (fun _ q h => ⟨emp, q, ⟨⟨rfl, rfl⟩, rfl, rfl⟩, h, join_comm (join_emp q)⟩)) (Fx.le_none _)
  · rintro γ q ⟨s, t, hs, ht, hj⟩
    exact ⟨t, s, ht, hs, join_comm hj⟩
  · refine CDerOn.case (𝓔 := effects (standard A)) (ε := Fx.none) (ε' := Fx.none) ok .part ?_ ?_
    all_goals
      refine CDerOn.conseq ok .part (CDerOn.app (ξ := Comp.nil.c.c) ok .part
        (CDerOn.stoup ok .part) _ (Fx.le_none _)) ?_
      rintro γ q ⟨⟨s, t, ⟨⟨hh, hc⟩, ht, ho⟩, hf, hj⟩, -⟩
      obtain rfl : s = emp := Prod.ext (Prod.ext (Prod.ext hh hc) ht) ho
      rw [join_func hj (join_comm (join_emp t))]
      exact (congrArg (t ∈ ·) (subst_sat (T := iThr A) _ _ γ)).mpr hf

end
end SSA.CASChoiceTyping.Proofs
