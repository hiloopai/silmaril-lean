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

/-- Open operands may pass a predicate as a value. Reconstructing it
from its extension preserves the whole function. -/
@[simp] theorem characteristic_relations {δ : TyEnv n} (ps : @Env _ _ T δ (predicateTypes σ)) :
    characteristic (relations ps) = ps := by
  funext i
  exact applyPred_ext (fun xs => Set.ext_iff.mp (congrFun (relations_characteristic (relations ps)) i) xs)

namespace Compile

variable (M : Model F) (δ : TyEnv n)

theorem eval_premise {k} {Δ : Ctx n k} (p : Ren (predicateTypes σ) Δ) (v : Ren Γ Δ)
    (b : Premise F σ Γ) (ρ : Env δ Δ) :
    (premise p v b).eval (model M) δ ρ = true ↔
      b.holds M δ (relations (p.pull ρ)) (v.pull ρ) :=
  Proofs.eval_premise M δ p v b ρ

variable {k : Nat} {Δ : Ctx n k}

theorem eval_alls (t : Formula F (under Γ Δ)) (ρ : Env δ Γ) :
    (alls Δ t).eval (model M) δ ρ = true ↔ ∀ xs, t.eval (model M) δ (Binders.extend ρ xs) = true :=
  Proofs.eval_alls M δ t ρ

theorem eval_and (p q : Formula F Γ) (ρ : Env δ Γ) :
    (cond p q (.bool false)).eval (model M) δ ρ = true ↔
      p.eval (model M) δ ρ = true ∧ q.eval (model M) δ ρ = true :=
  Proofs.eval_and M δ p q ρ

theorem eval_imp (p q : Formula F Γ) (ρ : Env δ Γ) :
    (cond p q (.bool true)).eval (model M) δ ρ = true ↔
      (p.eval (model M) δ ρ = true → q.eval (model M) δ ρ = true) :=
  Proofs.eval_imp M δ p q ρ

theorem eval_atom (p : Ren (predicateTypes σ) Δ) (v : Ren Γ Δ) (a : Atom F σ Γ) (ρ : Env δ Δ) :
    (atom p v a).eval (model M) δ ρ = true ↔
      (a.fact M δ (v.pull ρ)).holds (relations (p.pull ρ)) :=
  Proofs.eval_atom M δ p v a ρ

theorem eval_intersectionIn
    (test : ∀ {l} {Ξ : Ctx n l}, Ren Γ Ξ → Ren (predicateTypes σ) Ξ → Formula F Ξ)
    (P : Env δ Γ → Relations T σ δ → Prop)
    (h : ∀ {l} {Ξ : Ctx n l} (r : Ren Γ Ξ) (p : Ren (predicateTypes σ) Ξ) (ρ : Env δ Ξ),
      (test r p).eval (model M) δ ρ = true ↔ P (r.pull ρ) (relations (p.pull ρ)))
    (η : Env δ Γ) (i : Fin m) (xs : Args T σ δ i) :
    applyPred (σ i).types ((intersectionIn Γ test i).eval (model M) δ η) xs = true ↔
      ∀ X, P η X → xs ∈ X i :=
  Proofs.eval_intersectionIn M δ test P h η i xs

theorem eval_intersection (test : Test F σ) (P : Relations T σ δ → Prop)
    (h : ∀ {l} {Ξ : Ctx n l} (p : Ren (predicateTypes σ) Ξ) (ρ : Env δ Ξ),
      (test p).eval (model M) δ ρ = true ↔ P (relations (p.pull ρ)))
    (i : Fin m) (xs : Args T σ δ i) :
    applyPred (σ i).types ((intersection test i).value (model M) δ) xs = true ↔
      ∀ X, P X → xs ∈ X i :=
  Proofs.eval_intersection M δ test P h i xs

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
