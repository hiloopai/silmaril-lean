module

public import Silmaril.Logic.Lem.Classes.Adapter.Permutations.Defs
public import Silmaril.Logic.Lem.Library.Lists.Equality.Thms
public import Mathlib.Data.List.Permutation
import Silmaril.Proofs.Logic.Lem.Classes.Adapter.Permutations
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Order, dictionary passing and the permutation relation -/

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Permutations
open Core
open Recursion.Spine.Ordered.Qualified.Lists (Dict target)
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section

variable (isa : Bool)

theorem linked : Standard.linkSources (target isa) sources = .ok (project isa) := input.standard_ok _

/-- Both source functions take one dictionary on the element, even
though list_perm tests membership of a whole list. -/
theorem inferred :
    (context isa).qualified.lookup ["Caml_typedef", "list_distinct"] = some distinctType ∧
    (context isa).qualified.lookup ["Caml_typedef", "list_perm"] = some testType := by
  cases isa <;> constructor <;> lem_rfl

variable (δ : TyEnv 1) (d : Dict (δ 0).carrier) (x : (δ 0).carrier) (xs ys : List (δ 0).carrier)

theorem distinct_value :
    (distinct isa).apply δ d xs = Library.Lists.Equality.allDistinct d.1 xs :=
  Proofs.distinct_value ..

/-- All positions from left to right, including repeated outputs. -/
theorem insert_value : (insert isa).apply δ x xs = List.permutations'Aux x xs :=
  Proofs.insert_value ..

theorem perms_value : (perms isa).apply δ xs = xs.permutations' :=
  Proofs.perms_value ..

/-- No symmetry, reflexivity or coherence hypotheses. The probe is
the left operand of list equality and of every element comparison. -/
theorem test_value :
    (test isa).apply δ d xs ys = ys.permutations'.any (Examples.listEqualBy d.1 xs) :=
  Proofs.test_value ..

theorem nodup (h : Library.Lists.Equality.Structural d.1) :
    (distinct isa).apply δ d xs = true ↔ xs.Nodup := by
  rw [distinct_value]
  exact Library.Lists.Equality.distinct_iff h xs

theorem permutation (h : Library.Lists.Equality.Structural d.1) :
    (test isa).apply δ d xs ys = true ↔ xs.Perm ys := by
  rw [test_value]
  exact (Library.Lists.Equality.elem (Library.Lists.Equality.listEqual h) xs _).trans List.mem_permutations'

/-- Singleton lists detect every disagreement with structural equality. -/
theorem structural_of_permutation
    (h : ∀ xs ys : List (δ 0).carrier, (test isa).apply δ d xs ys = true ↔ xs.Perm ys) :
    Library.Lists.Equality.Structural d.1 := by
  intro x y
  have one := h [x] [y]
  simp [test_value, Examples.listEqualBy] at one
  exact one

end
end Silmaril.Logic.Lem.Classes.Adapter.Permutations
