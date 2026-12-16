module

public import Silmaril.SSA.AssertionPowerset.Structural.Thms
import Silmaril.Proofs.SSA.AssertionPowerset.Lifting.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.Spec

open _root_.SSA SSA.SepAlg
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S} {G : C.Schemas}
    {Γ : Ctx S} {L E M N : S.LTy} {P : S.CTy} {t s : LTm S Γ L P} {ext fr : Bool}

theorem lift_lab (h : LEqv t s) (γ : C.Env Γ) (x : C.Arg P) (Q : Post H (C.Exit L)) :
    C.EqDer G ext fr ⟨t, γ, x⟩ ⟨s, γ, x⟩ (C.need t γ x Q) Q :=
  Proofs.lift_lab h γ x Q

/-- (S8) Derived by induction through intermediate typings, including pure uniformity by simulation. -/
theorem proves_lab (e : LEqv t s) {W : C.Refine Γ P} {R : C.Refine Γ (.lab L)}
    (d : C.Typed t W R) : C.Proves G ext t s W R :=
  Proofs.proves_lab e d

theorem proves_rewrite {A : S.Ty} (r : LTm S (A :: Γ) L P) (v w : Tm S .pure Γ A)
    {W : C.Refine Γ P} {R : C.Refine Γ (.lab L)}
    (same : ∀ γ x a, a ∈ W γ x → C.interp.interpP v γ = C.interp.interpP w γ)
    (typed : C.Typed (r.subst₁ v) W R) : C.Proves G ext (r.subst₁ v) (r.subst₁ w) W R :=
  Proofs.proves_rewrite r v w same typed

end Silmaril.SSA.AssertionPowerset.Spec
