module

public import Silmaril.Logic.Lem.Recursion.NatMatch.Genlist.Defs
public import Silmaril.Logic.Lem.Recursion.NatMatch.Targets
import Silmaril.Proofs.Logic.Lem.Recursion.NatMatch.Genlist

/-! # List generation in the linked development and both target interpretations -/

public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch.Genlist
open Core

/-- Every prefix and next element can occur, so appending at the
end is necessary as well as sufficient. Descent alone needs no such law. -/
theorem agrees_iff {α : Type} (op : α → List α → List α) :
    generate op = expected ↔ ∀ x xs, op x xs = xs ++ [x] :=
  Proofs.agrees_iff op

/-- Exact condition for the range implementation to satisfy the
original checked arms at this instance, even on changed imports. -/
theorem solves_iff {I : TypeModel} {F : Fragment} (M : Model F) (δ : TyEnv 1)
    (e : Arms F .generate) (op : Term F Fin.elim0 combine) (ok : (Program.generate op).Validates M e) :
    e.Solves M δ (@expected (δ 0).carrier) ↔
      ∀ (x : (δ 0).carrier) (xs : List (δ 0).carrier), op.value M δ x xs = xs ++ [x] :=
  ((Program.generate op).solves_iff ok δ _).trans (eq_comm.trans (agrees_iff (op.value M δ)))

theorem linked_ok (isa : Bool) : Lem.Standard.linkSources (target isa) sources = .ok (project isa) :=
  inputs.standard_ok _

/-- No assumption on the builder. The source itself supplies snoc. -/
theorem linked (isa : Bool) (δ : TyEnv 1) : value isa δ = @expected (δ 0).carrier :=
  Proofs.linked isa δ

theorem length (isa : Bool) (δ : TyEnv 1) (mk : Nat → (δ 0).carrier) (n : Nat) :
    (value isa δ mk n).length = n := by simp [linked, expected]

theorem index (isa : Bool) (δ : TyEnv 1) (mk : Nat → (δ 0).carrier) (n i : Nat) (lt : i < n) :
    (value isa δ mk n)[i]? = some (mk i) := by simp [linked, expected, lt]

theorem after (isa : Bool) {v : Elaboration.World} (e : Elaboration.Extension (world isa) v)
    (δ : TyEnv 1) :
    let M := v.runtimeAt (e.types_eq.trans (project isa).development.files.extension.types_eq)
    M _ (e.hom _ (symbol isa).symbol) δ = @expected (δ 0).carrier := by
  have h := e.runtimeAt_reduct (project isa).development.files.extension.types_eq
  exact (congrFun (congrFun (congrFun h _) (symbol isa).symbol) δ).trans (linked isa δ)

theorem term_value (isa : Bool) (δ : TyEnv 1) :
    @Term.value _ (types isa) _ _ (runtime isa) (term isa) δ = @expected (δ 0).carrier := by
  let _ := types isa
  let r : Ref (world isa).frag 1 := ⟨_, (symbol isa).symbol, Ty.param⟩
  exact (eq_of_heq (r.eval_term Kind.generate.type.subst_id (runtime isa) δ (emptyEnv δ))).trans (linked isa δ)

open HOL4.FromLem

/-- Interpret the checked name simultaneously at all ground instances. -/
theorem hol4_model {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : Library O}
    (L : Link B (world false).frag S) (sep : B.Separated) (inj : Function.Injective L.name) :
    ∃ N : HOL4.Model S, @HOL4.FromLem.Standard _ (types false) B N.families ∧ Agrees L (runtime false) N ∧
      ∀ σ : Fin 1 → HOL4.Ty O 0, HEq (((closed L (term false)).subst σ).closed N)
        (@expected ((params N.families σ) 0).carrier) := by
  obtain ⟨_, std⟩ := realize_types sep (types false)
  obtain ⟨N, rfl, agree⟩ := realize std inj (runtime false)
  exact ⟨N, std, agree, fun σ => (closed_agrees std agree σ (term false)).trans (heq_of_eq (term_value false _))⟩

theorem isabelle (δ : TyEnv 1) (ρ : HOLLight.TypeValuation.{0}) :
    letI := types true
    let h := ToIsabelle.fits (term true)
    let N := (ToIsabelle.frame (term true)).model (runtime true) δ
    ∀ ν η, h.checked.denote N ρ ν η = ToIsabelle.encode (types true) δ ρ h.result (@expected (δ 0).carrier) := by
  let _ := types true
  intro h N ν η
  exact (h.denote ν (xs := emptyEnv δ) (fun j => j.elim0)).trans (congrArg _ (term_value true δ))

end Silmaril.Logic.Lem.Recursion.NatMatch.Genlist
