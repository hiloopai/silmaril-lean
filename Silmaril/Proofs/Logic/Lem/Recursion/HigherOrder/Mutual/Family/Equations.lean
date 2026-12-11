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

theorem pointwise {a : Instances G S} {u : Bodies F S} {M : Model F}
    (q : Solution a u M) (onto : Function.Surjective (table (D := D) a))
    (δ : TyEnv n) (f : Table S δ Id) : step u M δ f = f ↔ f = table a q.model δ := by
  classical
  have solved := (q.solves_iff _).mpr rfl
  refine ⟨fun h => ?_, fun e => e.symm ▸ solved δ⟩
  obtain ⟨v, hv⟩ := onto (Function.update (table a q.model) δ f)
  have here : table a v δ = f := by rw [hv, Function.update_self]
  have ok : solutions a u ⟨D, M⟩ v := by
    intro η
    by_cases same : η = δ
    · subst η; rw [here]; exact h
    · rw [hv, Function.update_of_ne same]; exact solved η
  exact here.symm.trans (congrArg (fun v => table a v δ) ((q.solves_iff _).mp ok))

variable {ps : List String} {R : Signature ps.length k} (e : Exports ps R)

private noncomputable def fill (i : Fin k) (η : TyEnv (e.sig i).params.length) : TyEnv ps.length :=
  Function.extend (e.index i) η fun _ => ⟨Unit, ()⟩

private theorem roundtrip (i : Fin k) (η : TyEnv (e.sig i).params.length) :
    e.project i (fill e i η) = η :=
  funext fun j => (e.injective i).extend_apply η (fun _ => ⟨Unit, ()⟩) j

theorem table_injective : Function.Injective (table (D := D) e.instances) := by
  intro v t eq
  funext σ ⟨i,h⟩
  cases h
  funext η
  rw [← roundtrip e i η]
  have agree := congrArg (fun f => env (f (fill e i η)) i) eq
  exact eq_of_heq ((e.at_instance v i _).symm.trans ((heq_of_eq agree).trans (e.at_instance t i _)))

private theorem carrier (i : Fin k) (η : TyEnv (e.sig i).params.length) :
    Val (fill e i η) (ctx R i) = Val η (e.sig i).result := by
  rw [← e.typed i, Val, Ty.denote_subst]
  change Val (e.project i (fill e i η)) _ = _
  rw [roundtrip]

theorem realizes_iff (f : ∀ δ, Table R δ Id) : (∃ v, table e.instances v = f) ↔ e.Coherent f := by
  constructor
  · rintro ⟨v, rfl⟩ i δ η eq
    exact (e.at_instance v i δ).trans ((congr_arg_heq (v _ (e.symbol i)) eq).trans (e.at_instance v i η).symm)
  · intro ok
    let impl i η := cast (carrier e i η) (env (f (fill e i η)) i)
    let v : Model e.fragment := fun _ c => c.property ▸ impl c.val
    refine ⟨v, funext fun δ => funext fun ⟨i,x⟩ => ?_⟩
    let η := e.project i δ
    have h : HEq (v _ (e.symbol i) η) (env (f (fill e i η)) i) := cast_heq _ _
    exact congrFun (eq_of_heq ((e.at_instance v i δ).trans (h.trans (ok i _ δ (roundtrip e i η))))) x

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Proofs
