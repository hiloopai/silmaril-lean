module

public import Silmaril.Logic.Lem.Numeric.Shallow.Test28.Defs
public import Silmaril.Logic.Lem.Numeric.Shallow.Targets
import all Silmaril.Logic.Lem.Numeric.Shallow.Test28.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Proofs.Logic.Lem.Numeric.Shallow.Test28

/-! # Specialization, native meaning and induced equations of the original test28 -/

public section
namespace Silmaril.Logic.Lem.Numeric.Test28
open scoped Shallow
variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle)

theorem admitted (r l : Nat) (a b : Core.Ty 0) :
    Adapter.InstanceType profile [r, l] [a] b ↔ b = .arr (Vector.vec a (l + r)) .nat := by
  simp [Adapter.InstanceType, profile, arg, Satisfies, Ty.erase, Core.NumExpr.eval, Core.Ty.specialize,
    Core.Ty.subst, Core.mappedArgs_eq, Vector.vec]

theorem specializes (r l : Nat) (a b : Core.Ty 0) :
    (∃ u, (linked ht).specialize name [r, l] [a] b = .ok u) ↔ b = .arr (Vector.vec a (l + r)) .nat := by
  refine (Adapter.standard_specialize_at _ (split ht).resolves (split ht).found).trans ?_
  exact ⟨fun h => (admitted ..).mp h.2.2, fun h =>
    ⟨by rcases ht with rfl | rfl <;> lem_rfl, by rcases ht with rfl | rfl <;> lem_rfl, (admitted ..).mpr h⟩⟩

/-- All element carriers and all splits, including empty segments. -/
theorem value : (split ht).atModel (carriers ht) = (fun _ _ _ _ => (1 : Nat)) :=
  Proofs.value ht

theorem imported (r l : Nat) (a : Core.Ty 0)
    (u : Adapter.Imported (linked ht).development.world (Elaboration.publicNames (linked ht).development.exports)
      name [r, l] [a] (.arr (Vector.vec a (l + r)) .nat)) :
    letI := Vector.types (linked ht).prepared.types
    ∀ xs : Fin (l + r) → Core.Val Fin.elim0 a,
      u.term.value ((linked ht).development.world.runtimeAt (carriers ht)) Fin.elim0 xs = (1 : Nat) := by
  obtain ⟨_, _, eq⟩ := (split ht).imported u (carriers ht) (split ht).resolves rfl rfl
  rw [value ht] at eq
  exact fun xs => congrFun (eq_of_heq eq) xs

/-- Independent right side of the target equation. The linked left
side obtains the numeral through the class instance. -/
def one (F : Core.Fragment) : profile.scheme.Body F := .lam (.size (.lit 1))

def data := (linked ht).development.world.dataIncludes (linked ht).development.files.extension.rules_eq (carriers ht)

def vectors :=
  let p := (linked ht).prepared
  (Adapter.operations {p.numericPart with primitives := p.vectors.symm ▸ p.numericPart.primitives}
    (linked ht).development.files.extension.rules_eq (carriers ht)).vec

theorem hol4 (v : HOL4.FromLem.Family.Vocabulary 1) :
    letI := Vector.types (linked ht).prepared.types
    ∀ ν ok, HOL4.FromLem.Family.family.holds ⟨_, (linked ht).development.world.runtimeAt (carriers ht)⟩
      (HOL4.FromLem.Basic.comparison v (Indreln.Binders.global ((split ht).family.symbol ν ok))
        ((one _).lower (data ht).hom (vectors ht).hom ν ok)) :=
  ((split ht).family.hol4_equations_iff (data ht) (vectors ht) (one _) v).mpr (value ht)

theorem isabelle :
    letI := Vector.types (linked ht).prepared.types
    ∀ ν ok, ToIsabelle.family.holds ⟨_, (linked ht).development.world.runtimeAt (carriers ht)⟩
      (ToIsabelle.comparison (Indreln.Binders.global ((split ht).family.symbol ν ok))
        ((one _).lower (data ht).hom (vectors ht).hom ν ok)) :=
  ((split ht).family.isabelle_equations_iff (data ht) (vectors ht) (one _)).mpr (value ht)

end Silmaril.Logic.Lem.Numeric.Test28
