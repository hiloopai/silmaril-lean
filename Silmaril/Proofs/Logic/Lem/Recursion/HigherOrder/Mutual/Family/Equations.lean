module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Defs
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Thms
public import Silmaril.Logic.Lem.Directives.Inline.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Proofs
open Core
variable {D : TypeModel} {n k : Nat} {F G : Fragment} {S : Signature n k}

theorem targets_iff (a : Instances G S) (u : Bodies F S) (N : Model (F.sum G)) :
    ClosedTargets (sides a u) N ↔ solutions a u ⟨D, N.reduct Hom.left⟩ (N.reduct Hom.right) := by
  rw [closedTargets_iff]
  have cell (i : Fin k) (δ : TyEnv n) :
      (sides a u i).1.value N δ = (sides a u i).2.value N δ ↔
        ∀ x, step u (N.reduct Hom.left) δ (table a (N.reduct Hom.right) δ) ⟨i,x⟩ =
          table a (N.reduct Hom.right) δ ⟨i,x⟩ := by
    unfold sides Term.value
    simp only [Directives.Inline.eval_subst, Term.eval_map]
    exact ⟨fun h => congrFun h.symm, fun h => (funext h).symm⟩
  exact ⟨fun h δ => funext fun x => (cell _ _).mp (h x.1 δ) x.2,
    fun h i δ => (cell i δ).mpr fun x => congrFun (h δ) ⟨i,x⟩⟩

theorem table_injective {ps : List String} {S : Signature ps.length k} (e : Exports ps S) :
    Function.Injective (table (D := D) e.instances) := by
  intro v t eq
  funext σ ⟨i,h⟩
  cases h
  funext η
  let δ : TyEnv ps.length := Function.extend (e.index i) η fun _ => ⟨Unit, ()⟩
  have project : (fun j => δ (e.index i j)) = η :=
    funext fun j => (e.injective i).extend_apply η _ j
  have value (m : Model e.fragment) :
      HEq ((e.instances i).value m δ) (m _ (e.symbol i) η) := by
    rw [← project]
    exact (e.ref i).eval_term (e.typed i) m δ (emptyEnv δ)
  have agree : (e.instances i).value v δ = (e.instances i).value t δ :=
    funext fun x => congrFun (congrFun eq δ) ⟨i,x⟩
  exact eq_of_heq ((value v).symm.trans ((heq_of_eq agree).trans (value t)))

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Proofs
