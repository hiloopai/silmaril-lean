module

public import Silmaril.SSA.CASTypedContext.Defs

public section
namespace SSA.CASTypedContext.Proofs

open Nom SepAlg CASChoice CASChoiceTyping CASContinuation
open Designated.Ref Designated.RAV.Atomic RAV RAV.Atomic
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] (P : Pure A)
noncomputable section

local macro "ok" : term => `((⟨by decide, by decide, by decide⟩ : Ref.CRuleD16.NoRoInv _))

theorem joined_der (Ax : CAx P.threads) (τ : P.sig.Ty) (G : CAssn P.threads []) :
    At P Ax (Designated.Ref.obsA P.threads [] 0 ∅) Fx.one (joined P τ) G.wk Fx.one G := by
  let q := emptyShare P
  unfold At joined
  refine .conseq (.forkL (F := G) (Φ := .top) (φ := Fx.one)
    (ε := (Fx.both Fx.none Fx.one : (effects P).E _))
    (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun γ _ _ a b ha hb _ _ => ?_) ?_ ?_)
    (fun _ p hp => ⟨emp, p, ⟨rfl, rfl⟩, hp, join_comm (join_emp p)⟩)
  · exact (show a = emp from ha).trans (show b = emp from hb).symm
  · refine .conseq (.sletRegR ?_ .hole) ?_
    · refine RunOrder.Ref.CDerOn.lam (𝓔 := effects P) (ε := Fx.one) ok .part ?_
      refine RunOrder.Ref.CDerOn.conseq ok .part (RunOrder.Ref.CDerOn.app (ξ := Comp.nil.c) ok .part
        (RunOrder.Ref.CDerOn.stoup ok .part) .unit (Fx.le_refl _)) ?_
      intro γ p hp
      refine (congrArg (p ∈ ·) (subst_sat (T := P.threads) _ _ γ)).mpr ?_
      exact ⟨p, emp, ⟨hp.1, by rw [hp.2]; exact Obs.noConfusion⟩, ⟨rfl, rfl⟩, join_emp _⟩
    · rintro γ p ⟨⟨a, b, ha, hb, hj⟩, -⟩
      obtain rfl : b = emp := Prod.ext hb.1 hb.2
      rw [join_func hj (join_emp a)]
      exact ha
  · refine RunOrder.Ref.CDerOn.join (𝓔 := effects P) (ξ := Comp.nil.c)
      (Q := q.wk) (F := G.wk) (ε := Fx.one) ok ?_
    refine RunOrder.Ref.CDerOn.conseq ok .part (RunOrder.Ref.CDerOn.app (ξ := Comp.nil.c) ok .part
      (RunOrder.Ref.CDerOn.stoup ok .part) .unit (Fx.le_refl _)) ?_
    rintro γ p ⟨a, b, ha, hb, hj⟩
    obtain rfl : a = emp := Prod.ext ha.1 ha.2
    rw [join_func hj (join_comm (join_emp b))]
    exact (congrArg (b ∈ ·) (subst_sat (T := P.threads) _ _ γ)).mpr hb

end
end SSA.CASTypedContext.Proofs
