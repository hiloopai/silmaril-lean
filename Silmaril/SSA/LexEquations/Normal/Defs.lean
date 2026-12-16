module

public import Silmaril.SSA.LexEquations.Closure.Thms
public import Silmaril.SSA.LexEquations.Reflection.Thms
public import Silmaril.SSA.Krishnaswami.Model.Consistent.Thms

/-! # Constructor normal forms for the unextended converse of (E3)

A new fragment result for Neel Krishnaswami, *ssa-v2*, `notes/ssa.md` §5 point 3.
-/

@[expose] public section

namespace SSA.LexEquations

variable {S : Sig} {Γ : Ctx S} {A : S.Ty}

/-- Expression equality with all intermediate terms at bottom effect. -/
abbrev ValueEq (a b : Tm S .pure Γ A) : Prop := ExprEq .value a.up b.up

/-- Closed constructor values. Neither atoms nor the empty type have constructors. -/
inductive Normal : {A : S.Ty} → Tm S .pure [] A → Prop
  | unit : Normal .unit
  | pair {A B : S.Ty} {a : Tm S .pure [] A} {b : Tm S .pure [] B} :
      Normal a → Normal b → Normal (.pair a b)
  | inl {A B : S.Ty} {a : Tm S .pure [] A} : Normal a → Normal (.inl (B := B) a)
  | inr {A B : S.Ty} {b : Tm S .pure [] B} : Normal b → Normal (.inr (A := A) b)

/-- A closing substitution with constructor values. -/
def NormalEnv (σ : Subst Γ []) : Prop := ∀ ⦃A : S.Ty⦄ (x : Var Γ A), Normal (σ x)

/-- Newest exits use the right injection. Earlier exits keep their tag on the left. -/
def exitTag : {L : Ctx S} → {A : S.Ty} → Var L A → Tm S .pure Γ A → Tm S .pure Γ (lty L).erase
  | _, _, .z, v => .inr v
  | _, _, .s x, v => .inl (exitTag x v)

/-- Regions built from branch, pure lets and pure cases. -/
inductive PureTree : {Γ L : Ctx S} → Rgn S Γ L → Prop
  | br {Γ L : Ctx S} {A : S.Ty} (x : Var L A) (a : Tm S .pure Γ A) : PureTree (.br x a)
  | let_ {Γ L : Ctx S} {A : S.Ty} (a : Tm S .pure Γ A) {r : Rgn S (A :: Γ) L} :
      PureTree r → PureTree (.let_ a r)
  | letpair {Γ L : Ctx S} {A B : S.Ty} (a : Tm S .pure Γ (.prod A B)) {r : Rgn S (B :: A :: Γ) L} :
      PureTree r → PureTree (.letpair a r)
  | case {Γ L : Ctx S} {A B : S.Ty} (a : Tm S .pure Γ (.sum A B))
      {l : Rgn S (A :: Γ) L} {r : Rgn S (B :: Γ) L} :
      PureTree l → PureTree r → PureTree (.case a l r)

end SSA.LexEquations
