module

public import Silmaril.Logic.Lem.Indreln.Compile.Defs
public import Silmaril.Logic.Lem.Indreln.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Compile

/-! # Correctness of the generated Core definitions in the full predicate model -/

public section

namespace Silmaril.Logic.Lem.Indreln

open Core Binders

variable {T : TypeModel} {n m d : Nat} {F : Fragment} {σ : Signature n m} {Γ : Ctx n d}

/-- Every predicate family, including the least one, is available to the
generated higher-order quantifiers. -/
@[simp] theorem relations_characteristic {δ : TyEnv n} (X : Relations T σ δ) :
    relations (characteristic X) = X :=
  Proofs.relations_characteristic δ X

/-- Truth on the full argument telescope determines a curried predicate. -/
theorem applyPred_ext {δ : TyEnv n} {f g : @Val n T δ (predTy Γ)}
    (h : ∀ xs, applyPred Γ f xs = true ↔ applyPred Γ g xs = true) : f = g :=
  Proofs.applyPred_ext δ h

namespace Compile

variable (M : Model F) (δ : TyEnv n)

theorem eval_premise {k} {Δ : Ctx n k} (p : Ren (predicateTypes σ) Δ) (v : Ren Γ Δ)
    (b : Premise F σ Γ) (ρ : Env δ Δ) :
    (premise p v b).eval (model M) δ ρ = true ↔
      b.holds M δ (relations (p.pull ρ)) (v.pull ρ) :=
  Proofs.eval_premise M δ p v b ρ

theorem eval_clause (p : Ren (predicateTypes σ) Γ) (r : Rule F σ) (ρ : Env δ Γ) :
    (clause p r).eval (model M) δ ρ = true ↔ r.closed M δ (relations (p.pull ρ)) :=
  Proofs.eval_clause M δ p r ρ

variable (B : Block F σ) (i : Fin m)

theorem eval_declaration (xs : Args T σ δ i) :
    applyPred (σ i).types ((declaration B i).value (model M) δ) xs = true ↔
      xs ∈ B.denotes M δ i :=
  Proofs.eval_declaration M δ B i xs

theorem eval_query (a : Atom F σ Γ) (ρ : Env δ Γ) :
    (query B a).eval (model M) δ ρ = true ↔ (a.fact M δ ρ).holds (B.denotes M δ) :=
  Proofs.eval_query M δ B a ρ

theorem eval_invoke (a : Atom F σ Γ) (ρ : Env δ Γ) :
    (invoke a).eval (extend B M) δ ρ = true ↔
      (a.fact M δ ρ).holds (B.denotes M δ) :=
  Proofs.eval_invoke M δ B a ρ

theorem value_eq :
    (declaration B i).value (model M) δ = characteristic (B.denotes M δ) i :=
  Proofs.value_eq M δ B i

@[simp] theorem reduct_extend : (extend B M).reduct Hom.left = M := rfl

theorem extend_rel :
    extend B M _ (Sum.inr (Symbol.rel i)) δ = characteristic (B.denotes M δ) i :=
  value_eq M δ B i

end Compile
end Silmaril.Logic.Lem.Indreln
