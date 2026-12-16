module

public import Silmaril.SSA.Krishnaswami.Lab.Derived.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Sig.ThrSig.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/ThrSigSubst.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

/-!
# Lifting to a signature with more actions: renaming, substitution, equations of values

`Tm.lift` of `Sig/ThrSig.lean` reads a term over `S` over `S.ext E src trg`.  It changes no type, so
these are the lemmas of `Sig/Hom.lean` with no cast.

* `Ren.OverL`, `Subst.OverL`: a renaming or a substitution over the larger signature that is the
  lift of one over `S` at each variable; `Ren.liftS`, `Subst.liftS`: the one there is.
* `Tm.lift_ren`, `Tm.lift_up`, `Tm.lift_subst`, and the cases `lift_wk`, `lift_subst₁`,
  `lift_subst₂`, `lift_substTop`, `lift_subst_pair`.
* `VEqv.lift`: an equation between values over `S` is one over the larger signature.
-/

@[expose] public section

namespace SSA

variable {S : Sig} {E : Type} {src trg : E → SSA.Ty S.Base}

local notation "S'" => Sig.ext S E src trg

/-! ## Renamings -/

/-- `ρ'` is the lift of `ρ` at each variable. -/
def Ren.OverL {Γ Δ : Ctx S} (ρ : Ren Γ Δ) (ρ' : Ren (S := S') Γ Δ) : Prop :=
  ∀ ⦃A : S.Ty⦄ (x : Var Γ A), ρ' x.lift = (ρ x).lift

/-- The lift of a renaming. -/
def Ren.liftS {Γ Δ : Ctx S} (ρ : Ren Γ Δ) : Ren (S := S') Γ Δ := fun _ x => (ρ x.unlift).lift

namespace Ren.OverL

variable {Γ Δ : Ctx S}

theorem liftS (ρ : Ren Γ Δ) : Ren.OverL (E := E) (src := src) (trg := trg) ρ ρ.liftS :=
  fun _ x => by show (ρ x.lift.unlift).lift = _; rw [Var.unlift_lift]

theorem id : Ren.OverL (E := E) (src := src) (trg := trg) (Ren.id Γ) (Ren.id (S := S') Γ) :=
  fun _ _ => rfl

theorem wk {A : S.Ty} : Ren.OverL (E := E) (src := src) (trg := trg)
    (Ren.wk (Γ := Γ) (A := A)) (Ren.wk (S := S')) := fun _ _ => rfl

end Ren.OverL

/-! ## Substitutions -/

/-- `σ'` is the lift of `σ` at each variable. -/
def Subst.OverL {Γ Δ : Ctx S} (σ : Subst Γ Δ) (σ' : Subst (S := S') Γ Δ) : Prop :=
  ∀ ⦃A : S.Ty⦄ (x : Var Γ A), σ' x.lift = (σ x).lift

/-- The lift of a substitution. -/
def Subst.liftS {Γ Δ : Ctx S} (σ : Subst Γ Δ) : Subst (S := S') Γ Δ :=
  fun _ x => (σ x.unlift).lift

end SSA
