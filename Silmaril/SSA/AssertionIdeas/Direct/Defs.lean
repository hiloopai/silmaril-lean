module

public import Silmaril.SSA.AssertionIdeas.Language.Thms
public import Silmaril.SSA.AssertionIdeas.Rewrites.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Denot.Thms

/-! # Refined direct and label judgments in Krishnaswami's powerset model (§7) -/

@[expose] public section
namespace Silmaril.SSA.AssertionIdeas

open AssertionPowerset _root_.SSA

universe u
variable {H : Type u} [SepAlg H] {S : Sig} (C : Spec H S)
  {Γ : Ctx S} {L : S.LTy} {ε : Eff} {A : S.Ty}

/-- A direct term's postcondition can use the immutable environment
as well as the returned value. -/
def Direct (a b : Tm S ε Γ A) (P : C.Env Γ → Set H)
    (Q : C.Env Γ → Post H (C.impl.ty A)) : Prop :=
  ∀ γ, Equation (P γ) (C.impl.interp a (C.forget γ)) (C.impl.interp b (C.forget γ)) (Q γ)

/-- A label takes its incoming argument as the last variable of D. -/
def entry : (K : S.CTy) → C.Refine Γ K → C.Env (K.ext Γ) → Set H
  | .reg, U, γ => U γ .unit
  | .lab _, U, γ => U γ.1 γ.2

/-- The stoup becomes the return type. Its contract is unchanged by
weakening along the fresh incoming argument. -/
def returns : (K : S.CTy) → C.Refine Γ (.lab L) → C.Env (K.ext Γ) → Post H (C.Exit L)
  | .reg, Q, γ => Q γ
  | .lab _, Q, γ => Q γ.1

end Silmaril.SSA.AssertionIdeas
