module

public import Silmaril.Logic.Lem.Numeric.Shallow.Matrix
public import Silmaril.Logic.Lem.Numeric.Shallow.Composition

/-! # Two specializations of the parsed matrix projection -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Matrix.Diagonal
open Core (NumExpr TypeModel)

/-- The element of a square matrix is itself a vector. Its length is
the diagonal index, which can be zero. -/
abbrev sizes (j : Fin 4) : NumExpr 2 := if j.val < 2 then .var 0 else .var 1
abbrev element (_ : Fin 1) : Ty 1 2 := .vector (.param 0) (.var 1)
abbrev range : List (Constraint 2) := [.le (.add (.var 1) (.lit 1)) (.var 0)]

theorem diagonal (ν : Assignment 2) (ok : Satisfies range ν) :
    Satisfies sc.ranges (fun j => (sizes j).eval ν) :=
  Solver.instance_sound sc sizes (by decide +kernel) ν ok

/-- A square of side n + 1 has a last diagonal entry at coordinate n. -/
abbrev last (j : Fin 2) : NumExpr 1 := if j.val = 0 then .add (.var 0) (.lit 1) else .var 0
abbrev square := Scheme.mk range (sc.body.subst element sizes)
abbrev corner := Scheme.mk [] (square.body.subst (Ty.param : Fin 1 → Ty 1 1) last)

theorem finalIndex (ν : Assignment 1) (ok : Satisfies [] ν) :
    Satisfies range (fun j => (last j).eval ν) :=
  Solver.instance_sound square last (by decide +kernel) ν ok

theorem bound (n : Nat) : (n+1)*n+n < (n+1)*(n+1) :=
  ((in_bounds.subst sizes diagonal).subst last finalIndex) (fun _ => n) (by simp [Satisfies])

def selected (T : TypeModel) : corner.Values (Vector.types T) :=
  fun ν _ _ xs => xs ⟨(ν 0+1)*ν 0+ν 0, bound (ν 0)⟩

variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle)

theorem native :
    Scheme.Values.pull (Scheme.Values.pull ((cell ht).atModel (carriers ht)) element sizes diagonal)
      Ty.param last finalIndex = selected (linked ht).prepared.types := by
  rw [value ht]
  rfl

abbrev composed := Scheme.mk [] (sc.body.subst (fun j => (element j).subst (Ty.param : Fin 1 → Ty 1 1) last)
  (fun j => (sizes j).subst last))

/-- Compose the two substitutions before compiling a call to the
actual public symbol, keeping all four original size arguments. -/
def call : composed.Body (linked ht).development.world.frag :=
  ((cell ht).family.global (fun j => (element j).subst Ty.param last) (fun j => (sizes j).subst last)
    (admitted_comp sizes last diagonal finalIndex)).expr

theorem direct_value :
    composed.denote ((linked ht).development.world.runtimeAt (carriers ht)) (call ht) =
      selected (linked ht).prepared.types := by
  unfold call
  erw [(cell ht).family.denote_pull]
  exact (eq_of_heq (Scheme.Values.pull_comp element sizes Ty.param last diagonal finalIndex _)).symm.trans (native ht)

abbrev batch :=
  letI := Vector.types (linked ht).prepared.types
  composed.definitions (primitives ht).hom (operators ht).hom (call ht)

theorem hol4 (v : HOL4.FromLem.Family.Vocabulary 1) (stem : String) :
    composed.hol4Values v stem (batch ht) ((linked ht).development.world.runtimeAt (carriers ht)) =
      selected (linked ht).prepared.types :=
  (composed.hol4_compile (primitives ht) (operators ht) (call ht) v stem).trans (direct_value ht)

theorem isabelle :
    composed.isabelleValues (batch ht) ((linked ht).development.world.runtimeAt (carriers ht)) =
      selected (linked ht).prepared.types :=
  (composed.isabelle_compile (primitives ht) (operators ht) (call ht)).trans (direct_value ht)

end Silmaril.Logic.Lem.Numeric.Matrix.Diagonal
