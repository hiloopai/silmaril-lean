module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.ListExtra.Thms
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Zip.Thms
public import Silmaril.Logic.Lem.Library.Lists.Equations.Thms
public import Silmaril.Logic.Lem.Elaboration.World.Thms
import Silmaril.Proofs.Logic.Lem.Library.Lists.Extra.Printers

/-! # Compare the linked recursive selectors with independent LAST, FRONT and ZIP operations -/

public section
namespace Silmaril.Logic.Lem.Library.Lists.Extra.Printers
open Core Elaboration Recursion.Spine.Ordered
open ListExtra (value Op standardFailure)
variable {α : Type}

/-- The singleton and long clauses of LAST and List.last leave precisely nil open. -/
theorem last_clauses (g : List α → α) :
    ((∀ x, g [x] = x) ∧ (∀ x y xs, g (x :: y :: xs) = g (y :: xs))) ↔
      g = Extra.last (g []) :=
  Proofs.last_clauses g

theorem front_clauses (g : List α → List α) :
    (g [] = [] ∧ (∀ x, g [x] = []) ∧ (∀ x y xs, g (x :: y :: xs) = x :: g (y :: xs))) ↔
      g = List.dropLast :=
  Proofs.front_clauses g

variable (isa : Bool) (δ : TyEnv 1) (σ : TyEnv 2)

theorem last_agrees_iff (g : List (δ 0).carrier → (δ 0).carrier)
    (one : ∀ x, g [x] = x) (more : ∀ x y xs, g (x :: y :: xs) = g (y :: xs)) :
    (value .last isa).apply δ = g ↔ g [] = (δ 0).point := by
  refine ⟨fun e => (congrFun e.symm []).trans (ListExtra.last_empty isa δ), fun e => ?_⟩
  exact (ListExtra.linked .last isa δ).trans ((congrArg Extra.last e.symm).trans
    ((last_clauses g).mp ⟨one, more⟩).symm)

theorem init_agrees_iff (g : List (δ 0).carrier → List (δ 0).carrier) :
    (value .init isa).apply δ = g ↔
      g [] = [] ∧ (∀ x, g [x] = []) ∧ (∀ x y xs, g (x :: y :: xs) = x :: g (y :: xs)) := by
  rw [front_clauses]
  exact ⟨fun e => e.symm.trans (funext (ListExtra.init isa δ)), fun e => (funext (ListExtra.init isa δ)).trans e.symm⟩

/-- The domain of the source lemma init_last_append is exact. -/
theorem reconstruct_iff (xs : List (δ 0).carrier) :
    List.append ((value .init isa).apply δ xs) [(value .last isa).apply δ xs] = xs ↔ xs ≠ [] := by
  rw [ListExtra.init]
  refine ⟨(fun e h => by subst xs; cases e), fun h => ?_⟩
  rw [ListExtra.last isa δ xs h]; exact List.dropLast_append_getLast h

/-- Compare independent Standard links, including at unequal lengths. -/
theorem ordinary_zip (other : Bool) :
    (value .zip isa).apply σ = (Zip.value other).apply σ :=
  (funext fun xs => funext (ListExtra.zipSameLength isa σ xs)).trans (Zip.linked other σ).symm

/-- Compare with HOL4 ZIP, taking a *pair*. No equal-length premise is needed. -/
theorem zip_pair (g : List (σ 0).carrier × List (σ 1).carrier → List ((σ 0).carrier × (σ 1).carrier))
    (left : ∀ ys, g ([], ys) = []) (right : ∀ xs, g (xs, []) = [])
    (both : ∀ x xs y ys, g (x :: xs, y :: ys) = (x, y) :: g (xs, ys)) :
    (value .zip isa).apply σ = Function.curry g :=
  funext fun xs => funext fun ys => (ListExtra.zipSameLength isa σ xs ys).trans
    (Equations.zip_eq (Function.curry g) left right both xs ys).symm

/-- Under a different total interpretation of the imported failure function,
agreement at a mismatch requires an empty result at the *actual message*. -/
theorem zip_agrees_iff (err : ListExtra.Failure) (xs : List (σ 0).carrier) (ys : List (σ 1).carrier) :
    @Op.fn ListExtra.world.types err .zip σ xs ys = (value .zip isa).apply σ xs ys ↔
      xs.length = ys.length ∨ Op.zip.bad err (listCarrier (prodCarrier (σ 0) (σ 1))) = [] := by
  rw [ListExtra.zipSameLength]
  exact Extra.zip_iff _ xs ys

theorem after {v : World} (e : Extension (ListExtra.finalWorld isa) v) (op : Op) (τ : TyEnv op.params.length) :
    let M := v.runtimeAt (e.types_eq.trans (ListExtra.project isa).development.files.extension.types_eq)
    M _ (e.hom _ (value op isa).symbol) τ = @Op.fn (ListExtra.types isa) standardFailure op τ := by
  have h := e.runtimeAt_reduct (ListExtra.project isa).development.files.extension.types_eq
  exact (congrFun (congrFun (congrFun h _) (value op isa).symbol) τ).trans (ListExtra.linked op isa τ)

example : (value .zip isa).apply (fun _ => ⟨Bool, false⟩) [false, true] [true] = [(false, true)] := by
  erw [ListExtra.zipSameLength]
  rfl

example : (value .last isa).apply (fun _ => ⟨Bool, false⟩) ≠ Extra.last true :=
  fun h => Bool.false_ne_true ((ListExtra.last_empty isa _).symm.trans (congrFun h []))

end Silmaril.Logic.Lem.Library.Lists.Extra.Printers
