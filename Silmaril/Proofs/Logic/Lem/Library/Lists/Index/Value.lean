module

public import Silmaril.Logic.Lem.Library.Lists.Index.Defs
import Silmaril.Proofs.Logic.Lem.Library.Lists.Index.Compiler
import Silmaril.Proofs.Logic.Lem.Library.Lists.Index.Constructors
import Silmaril.Proofs.Logic.Lem.Library.Lists.Index.Numeric
import Silmaril.Logic.Lem.Directives.Inline.Thms

/-! Solve the two checked arms with optional list indexing. -/

public section
namespace Silmaril.Logic.Lem.Library.Lists.Index.Proofs
open Core Elaboration Recursion.Spine
open scoped Shallow
open Recursion (emptyEnv)
set_option maxRecDepth 30000
attribute [local irreducible] project Index.origin
variable (isa : Bool)

theorem data_std :
    @Model.reduct (types isa) _ _ (world isa).data (runtime isa) = @Data.model (types isa) := by
  have gen (w : World) {D} (eq : w.types = D) (hr : w.rules.isSome) :
      @Model.reduct D _ _ w.data (w.runtimeAt eq) = @Data.model D := by
    cases eq; exact w.dataLaw hr
  exact gen (world isa) _ (by rw [(project isa).development.files.extension.rules_eq]; rfl)

theorem lists_std :
    @Model.reduct (types isa) _ _ (world isa).lists (runtime isa) = @Core.Lists.model (types isa) := by
  have gen (w : World) {D} (eq : w.types = D) (hr : w.rules.isSome) :
      @Model.reduct D _ _ w.lists (w.runtimeAt eq) = @Core.Lists.model D := by
    cases eq; exact w.listsLaw hr
  exact gen (world isa) _ (by rw [(project isa).development.files.extension.rules_eq]; rfl)

variable (δ : TyEnv 1)

private theorem step_value (η : @Env _ _ (types isa) δ row) (x : (δ 0).carrier)
    (xs : List (δ 0).carrier) (n : Nat) :
    @Term.eval _ (types isa) _ (runtime isa) δ _ _ _ (step isa) η x xs n =
      if n = 0 then rep isa δ (some x) else η 0 (η 1) (n - 1) := by
  let _ := types isa
  let ρ : Env δ ctx := ((η.push (a := elt) x).push (a := elt.list) xs).push (a := .nat) n
  rw [step_eq, yes_eq]
  change ((Data.cond result).map (world isa).data).eval (runtime isa) δ ρ
    ((cond isa).eval (runtime isa) δ ρ)
    (((justRef isa).term (just_type isa)).eval (runtime isa) δ ρ x)
    (η 0 (η 1) ((decrement isa).eval (runtime isa) δ ρ)) = _
  erw [Term.eval_map, data_std, Data.eval_cond, j_eval, decrement_eq]
  have pred : (cond isa).eval (runtime isa) δ ρ = true ↔ n = 0 := condition_eq isa δ ρ
  by_cases h : n = 0
  · erw [ite_eq_left (pred.mpr h), ite_eq_left h]
  erw [ite_eq_right (mt pred.mp h), ite_eq_right h]
  rfl

theorem valid :
    letI := types isa
    (arms isa).Valid ((runtime isa).sum (solution isa)) := by
  let _ := types isa
  let M := (runtime isa).sum (solution isa)
  rw [formed]
  intro δ xs
  cases xs with
  | nil =>
    change _ = (bindSelf (base isa)).eval M δ (emptyEnv δ) []
    erw [bindSelf_eval, base_eq]
    funext n
    exact (n_eval isa δ _).symm
  | cons x xs =>
    change _ = (form (base isa) (step isa)).cons.eval M δ (((emptyEnv δ).push x).push xs) (x :: xs)
    dsimp only [form, atHead]
    erw [bindSelf_eval, Directives.Inline.eval_apply, Indreln.Binders.eval_rename]
    funext n
    erw [step_value]
    cases n <;> rfl

theorem implements (q : Compiled (arms isa)) :
    letI := types isa
    solution isa = (Elaboration.define (s := ⟨1, indexType⟩) (body isa q)).model (runtime isa) :=
  (q.implements _ _ _ _ (data_std isa) (lists_std isa) _).mp (valid isa)

end Silmaril.Logic.Lem.Library.Lists.Index.Proofs
