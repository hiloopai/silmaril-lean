module

public import Silmaril.Logic.Lem.Indreln.Positive.Compile.Defs
public import Silmaril.Logic.Lem.Indreln.Positive.Thms
import Silmaril.Logic.Lem.Indreln.Binders.Thms

public section
namespace Silmaril.Logic.Lem.Indreln.Positive.Compile.Proofs

open Core Binders
variable {T : TypeModel} {n m : Nat} {F : Fragment} {σ : Signature n m}
  (M : Model F) (δ : TyEnv n)

private theorem eval_clause (r : Clause F σ) (ps : Env δ (predicateTypes σ)) :
    (clause r).eval (Indreln.Compile.model M) δ ps = true ↔
      ∀ ρ, r.enabled M δ (relations ps) ρ → (r.result M δ (relations ps) ρ).holds (relations ps) := by
  simp only [clause, Indreln.Compile.eval_alls, Indreln.Compile.eval_imp, Indreln.Compile.eval_atom,
    Term.eval_map, Clause.enabled, Clause.result, characteristic_relations, pull_outer]
  rfl

theorem eval_clauses (rs : List (Clause F σ)) (ps : Env δ (predicateTypes σ)) :
    (clauses rs).eval (Indreln.Compile.model M) δ ps = true ↔ Closed M δ rs (relations ps) := by
  unfold Closed
  induction rs with
  | nil => exact ⟨fun _ _ hr => (List.not_mem_nil hr).elim, fun _ => rfl⟩
  | cons r rs ih => simp only [clauses, Indreln.Compile.eval_and, eval_clause, ih, List.forall_mem_cons]

theorem eval_declaration (rs : List (Clause F σ)) (h : Monotone (consequences M δ rs))
    (i : Fin m) (xs : Args T σ δ i) :
    applyPred (σ i).types ((declaration rs i).value (Indreln.Compile.model M) δ) xs = true ↔
      xs ∈ denotes M δ rs h i := by
  rw [mem_iff]
  apply Indreln.Compile.eval_intersection M δ _ (Closed M δ rs)
  intro d Γ p ρ
  rw [eval_rename, eval_clauses]

end Silmaril.Logic.Lem.Indreln.Positive.Compile.Proofs
