module

public import Silmaril.SSA.LexEquations.Expression.Thms

/-! A grammar for finite computations in evaluation order. -/

@[expose] public section

namespace SSA.ExpressionReflection

open LexEquations

variable {S : Sig}

/-- One constructor applied to variables. -/
inductive Simple : {Γ : Ctx S} → {A : S.Ty} → Tm S .pure Γ A → Prop
  | var {Γ : Ctx S} {A : S.Ty} (x : Var Γ A) : Simple (.var x)
  | unit {Γ : Ctx S} : Simple (.unit (Γ := Γ))
  | pair {Γ : Ctx S} {A B : S.Ty} (x : Var Γ A) (y : Var Γ B) : Simple (.pair (.var x) (.var y))
  | inl {Γ : Ctx S} {A B : S.Ty} (x : Var Γ A) : Simple (.inl (B := B) (.var x))
  | inr {Γ : Ctx S} {A B : S.Ty} (x : Var Γ B) : Simple (.inr (A := A) (.var x))

/-- Instructions and destructors have variable operands. Evaluation after
a sum test is distributed to its branches. There are no loops. -/
inductive Focus : {Γ : Ctx S} → {A : S.Ty} → Tm S .imp Γ A → Prop
  | ret {Γ : Ctx S} {A : S.Ty} (x : Var Γ A) : Focus (.var x)
  | build {Γ : Ctx S} {A B : S.Ty} {v : Tm S .pure Γ A} {k : Tm S .imp (A :: Γ) B} :
      Simple v → Focus k → Focus (.let_ v.up k)
  | pop {Γ : Ctx S} {B : S.Ty} (p : S.POp) (x : Var Γ (S.psrc p)) {k : Tm S .imp (S.ptrg p :: Γ) B} :
      Focus k → Focus (.let_ (.pop p (.var x)) k)
  | eop {Γ : Ctx S} {B : S.Ty} (f : S.EOp) (x : Var Γ (S.esrc f)) {k : Tm S .imp (S.etrg f :: Γ) B} :
      Focus k → Focus (.let_ (.eop f (.var x)) k)
  | split {Γ : Ctx S} {A B C : S.Ty} (x : Var Γ (.prod A B)) {k : Tm S .imp (B :: A :: Γ) C} :
      Focus k → Focus (.letpair (.var x) k)
  | branch {Γ : Ctx S} {A B C : S.Ty} (x : Var Γ (.sum A B))
      {k : Tm S .imp (A :: Γ) C} {l : Tm S .imp (B :: Γ) C} :
      Focus k → Focus l → Focus (.case (.var x) k l)
  | empty {Γ : Ctx S} {A : S.Ty} (x : Var Γ .zero) : Focus (.abort (A := A) (.var x))

/-- Reach a focused term without using equations outside the given fragment. -/
def Focusable {Γ : Ctx S} {A : S.Ty} (F : Fragment) (a : Tm S .imp Γ A) : Prop :=
  ∃ b, Focus b ∧ ExprEq F a b

end SSA.ExpressionReflection
