module

public import Silmaril.Logic.Lem.Directives.Refactoring.Imports.Defs
public import Silmaril.Logic.Lem.ToIsabelle.Equations
public import Silmaril.Logic.HOL4.FromLem.Basic.Thms

/-! # Using a migration equation at every occurrence, including under binders -/

public section
namespace Silmaril.Logic.Lem.Directives.Refactoring.Imports
open Core Elaboration

variable {u v : World} {e : Extension u v} {s : Scheme} {k : Key}
  {rhs : Body u.frag s} (h : Equation (s := s) e k rhs)
  {n d : Nat} {Γ : Ctx n d} (τ : Fin s.arity → Ty n)

private theorem lawAt {D : TypeModel} (hd : v.types = D) :
    @Term.value _ D _ _ (v.runtimeAt hd) (rhs.map e.hom) = v.runtimeAt hd s h.symbol := by
  cases hd; exact h.law

/-- The new value equals the import expression in the *preceding* runtime. -/
theorem Equation.original :
    v.runtimeAt e.types_eq s h.symbol = @Term.value _ u.types _ _ u.runtime rhs := by
  rw [← lawAt h e.types_eq]; funext δ; simp only [Term.value, Term.eval_map, e.runtime_reduct]

/-- Instantiate the independent import expression under any local
context. The identity at the new key is the one used on the left. -/
theorem Equation.same :
    Linker.Same v.frame (Term.global (Γ := Γ) ⟨s, h.symbol, τ⟩)
      (Linker.insertBody ⟨s, h.symbol, τ⟩ (rhs.map e.hom)) :=
  fun δ ρ => (Linker.eval_insertBody v.runtime _ _ h.law δ ρ).symm

/-- The generated target models validate the equation at every substitution.
An independent native printer for an imported operation still needs its own proof. -/
theorem Equation.targets (V : HOL4.FromLem.Family.Vocabulary n) :
    let x : Term v.frag Fin.elim0 (s.body.subst τ) := .global ⟨s, h.symbol, τ⟩
    let y := Linker.insertBody (Γ := Fin.elim0) ⟨s, h.symbol, τ⟩ (rhs.map e.hom)
    let m : Interpretation v.frag := ⟨v.types, v.runtime⟩
    HOL4.FromLem.Family.family.holds m (HOL4.FromLem.Basic.comparison V x y) ∧
      ToIsabelle.family.holds m (ToIsabelle.comparison x y) :=
  ⟨(HOL4.FromLem.Basic.comparison_iff ..).mpr (h.same τ), (ToIsabelle.comparison_iff ..).mpr (h.same τ)⟩

end Silmaril.Logic.Lem.Directives.Refactoring.Imports
