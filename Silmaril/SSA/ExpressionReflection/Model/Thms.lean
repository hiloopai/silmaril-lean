module

public import Silmaril.SSA.ExpressionReflection.Model.Defs
import Silmaril.Proofs.SSA.ExpressionReflection.Model

/-! A separating interpretation with arbitrary pure call data. -/

public section

namespace SSA.ExpressionReflection

variable {S : Sig} {Γ Δ : Ctx S} {X Y Z : S.Base → Type}

theorem map_inj (f : ∀ b, X b → Y b) (i : ∀ b, Function.Injective (f b)) (A : S.Ty) :
    Function.Injective (mapData f A) :=
  Proofs.map_inj f i A

theorem map_comp (f : ∀ b, X b → Y b) (g : ∀ b, Y b → Z b)
    (A : S.Ty) (a : A.interp X) :
    mapData g A (mapData f A a) = mapData (fun b x => g b (f b x)) A a :=
  Proofs.map_comp f g A a

theorem reify_move (ρ : Ren Γ Δ) (A : S.Ty) (v : Data Γ A) :
    reify A (move ρ A v) = (reify A v).ren ρ :=
  Proofs.reify_move ρ A v

/-- Every functional table over a possible context extends to a model
on types. There is no finiteness assumption on the table. -/
theorem realize (h : Possible Γ) (t : Table Γ) (ht : t.Functional) :
    ∃ M : Model S, Nonempty (Realizes M t) :=
  Proofs.realize h t ht

end SSA.ExpressionReflection
