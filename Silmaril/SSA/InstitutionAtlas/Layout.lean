module

public import Silmaril.SSA.IndexedKrishnaswami.Regrouping
public import Silmaril.SSA.CalculusInstitution.Translations
public import Silmaril.SSA.CalculusInstitution.Validity

/-!
# Redundant conversions on the two sides of a call

Use Neel Krishnaswami's λ_iter to pass several fields to a computation
with several possible exits. On each side, group by rows and undo the
grouping. Only values move. Neither producer nor consumer is reordered.
-/

@[expose] public section

namespace Silmaril.SSA.InstitutionAtlas.Layout

open _root_.SSA _root_.SSA.Indexed _root_.SSA.Indexed.Iter
open CalculusInstitution CategoryTheory

variable {S T : Sig} {Γ : Ctx S} {n m p q : Nat} (A : Fin n → S.Ty) (B : Fin m → S.Ty)
    {a : Fin p → Nat} {b : Fin q → Nat}
    (fields : (Σ i, Fin (a i)) ≃ Fin n) (exits : (Σ j, Fin (b j)) ≃ Fin m)
    (args : Tm S .imp Γ (Indexed.product.fold A)) (body : Tm S .imp (Indexed.product.fold A :: Γ) (sum.fold B))

/-- Both layouts may permute positions and contain empty rows. -/
def conversions : Equation (direct .imp) S :=
  ⟨(Γ, sum.fold B),
    .let_ (.let_ (.let_ args (nestProd A fields (.var .z)).up) (flattenProd A fields (.var .z)).up)
          (.let_ (.let_ body (nestSum B exits (.var .z)).up) (flattenSum B exits (.var .z)).up),
    .let_ args body⟩

theorem cancel :
    Eqv (conversions A B fields exits args body).lhs (conversions A B fields exits args body).rhs :=
  .let_congr (flatten_nestProd_strict A fields args) (flatten_nestSum_strict B exits body)

universe w v u i

/-- Transfer the optimization to λ_lab through the dispatch continuation.
The signature link and the family of categorical models are arbitrary. -/
theorem dispatch_valid {H : Type i} (K : H → World.{w,v,u}) (link : S ⟶ T)
    (M : ((Freyd.lab.inFamily K).room T).Mod) :
    ((Freyd.lab.inFamily K).room T).Sat M
      ⟨S, link, toLabel S (conversions A B fields exits args body)⟩ :=
  ((Freyd.C K .imp).satisfaction T M ⟨S, link, conversions A B fields exits args body⟩).mpr
    (Freyd.iter_sound K link _ (cancel A B fields exits args body) M)

end Silmaril.SSA.InstitutionAtlas.Layout
