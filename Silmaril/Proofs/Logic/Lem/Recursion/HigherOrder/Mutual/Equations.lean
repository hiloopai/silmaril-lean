module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Defs
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Thms
public import Silmaril.Logic.Lem.Directives.Inline.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Proofs
open Core

variable {D : TypeModel} {n k : Nat} {F : Fragment} {S : Signature n k}
  (u : Bodies F S) (N : Model (F.sum S.fragment)) (δ : TyEnv n)

theorem restored_eval {d} {Γ : Ctx n d} (i : Fin k) (ρ : Env δ Γ) :
    (restored u i).eval N δ ρ = (u i).eval (N.reduct Hom.left) δ (env (S.table (N.reduct Hom.right) δ)) := by
  rw [restored, Directives.Inline.eval_subst, Term.eval_map]
  apply congrArg
  funext j
  rw [Term.eval_map, Signature.eval_function]
  rfl

theorem targets_iff :
    ClosedTargets (sides u) N ↔ solutions u ⟨D, N.reduct Hom.left⟩ (N.reduct Hom.right) := by
  rw [closedTargets_iff]
  have cell (i : Fin k) (η : TyEnv n) :
      (sides u i).1.value N η = (sides u i).2.value N η ↔
        ∀ a, step u (N.reduct Hom.left) η (S.table (N.reduct Hom.right) η) ⟨i, a⟩ =
          S.table (N.reduct Hom.right) η ⟨i, a⟩ := by
    unfold sides Term.value
    rw [Term.eval_map, Signature.eval_function, restored_eval]
    exact ⟨fun h => congrFun h.symm, fun h => (funext h).symm⟩
  exact ⟨fun h η => funext fun x => (cell _ _).mp (h x.1 η) x.2,
    fun h i η => (cell i η).mpr fun a => congrFun (h η) ⟨i, a⟩⟩

/-- Reification of the restored bodies at a bound argument suffices
for agreement on arbitrary total candidate tables. -/
theorem saturated (u : Bodies F S) (M : Model F) (δ : TyEnv n)
    (data : Hom Data.fragment F) (hd : M.reduct data = Data.model)
    (r : ∀ i, Recursion.Body F S (one (S.dom i)) (S.cod i))
    (typed : ∀ i, Demand data S (Directives.Inline.apply (restored u i) (.var 0)) (r i)) :
    step u M δ = (Group.mk fun i => .plain (r i)).step (m := Id) M := by
  classical
  funext f x
  -- Extend this one instance to an arbitrary interpretation of the schemes.
  let v : ∀ η, Table S η Id := fun η =>
    if h : δ = η then h ▸ f else fun y => ((S.cod y.1).denote η).point
  let N := M.sum (S.model v)
  have here : S.table (N.reduct Hom.right) δ = f := by
    change v δ = f
    simp only [v, ↓reduceDIte]
  obtain ⟨i,a⟩ := x
  have e := (typed i).eval N hd δ ((emptyEnv δ).push a)
  erw [Directives.Inline.eval_apply, restored_eval, here] at e
  exact e

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Proofs
