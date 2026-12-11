module

public import Silmaril.Logic.Lem.Numeric.Shallow.Indexed.Defs
public import Silmaril.Logic.Lem.Numeric.Shallow.Targets
import all Silmaril.Logic.Lem.Numeric.Shallow.Indexed.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Proofs.Logic.Lem.Numeric.Shallow.Indexed

/-! # The entire inferred family, its typed imports and its induced target models -/

public section
namespace Silmaril.Logic.Lem.Numeric.Indexed
open scoped Shallow
attribute [local irreducible] linked prior g mkTypes tagTypes packTypes
variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle)

theorem world_eq : (linked ht).development.world = installed ht := Proofs.world_eq ht

/-- Equation at the two public spellings in the earlier file. -/
theorem composition :
    present mk_shape ((mk ht).atModel (after ht)) =
      inject (present tag_shape ((tag ht).atModel (before ht)))
        (present pack_shape ((pack ht).atModel (before ht))) :=
  Proofs.composition ht

/-- Equation against the tagged injections in the datatype interpretation. -/
theorem value : present mk_shape ((mk ht).atModel (after ht)) = injections ht :=
  Proofs.value ht

abbrev instanceType (n : Nat) (a : Core.Ty 0) :=
  Core.Ty.arr (Vector.vec (.list a) n) (.named ⟨["Nodes"], "pack", 1, 1⟩ (fun _ => n) (fun _ => a))

theorem admitted (n : Nat) (a b : Core.Ty 0) :
    Adapter.InstanceType (profile mkTypes) [n] [a] b ↔ b = instanceType n a := by
  rw [mk_shape]
  simp [Adapter.InstanceType, profile, mkSpec, Satisfies, Ty.erase, Core.NumExpr.eval, Core.Ty.specialize,
    Core.Ty.subst, Core.mappedArgs_eq, Vector.vec, instanceType, box, width, element]

theorem specializes (n : Nat) (a b : Core.Ty 0) :
    (∃ u, (linked ht).specialize name [n] [a] b = .ok u) ↔ b = instanceType n a := by
  refine (Adapter.standard_specialize_at _ (mk ht).resolves (mk ht).found).trans ?_
  exact ⟨fun h => (admitted ..).mp h.2.2, fun h =>
    ⟨by rcases ht with rfl | rfl <;> lem_rfl, by rcases ht with rfl | rfl <;> lem_rfl, (admitted ..).mpr h⟩⟩

private theorem present_at {p q : Arrow} {U : Core.TypeModel} (h : p = q) (v : (profile p).scheme.Values U)
    (ν : Assignment 1) (ok : Satisfies [] ν) (δ : Core.TyEnv 1) :
    HEq (v ν ok δ) (present h v ν ok δ) := by cases h; rfl

theorem imported (n : Nat) (a : Core.Ty 0)
    (u : Adapter.Imported (linked ht).development.world (Elaboration.publicNames (linked ht).development.exports)
      name [n] [a] (instanceType n a)) :
    letI := T ht
    u.term.value ((linked ht).development.world.runtimeAt (after ht)) Fin.elim0 =
      injections ht [n].get (by simp [profile, Satisfies]) (fun i => ([a].get i).denote Fin.elim0) := by
  obtain ⟨ok, _, eq⟩ := (mk ht).imported u (after ht) (mk ht).resolves rfl rfl
  have raw := eq.trans (present_at mk_shape _ _ ok _)
  rw [value ht] at raw; exact eq_of_heq raw

theorem hol4 (v : HOL4.FromLem.Family.Vocabulary 1) (stem : String) :
    present mk_shape ((profile mkTypes).scheme.hol4Values v stem (batch ht) ((world ht).runtimeAt (before ht))) =
      injections ht :=
  (congrArg (present mk_shape) (Scheme.hol4_compile _ (data ht) (vec ht) (body ht) v stem)).trans (Proofs.native ht)

theorem isabelle :
    present mk_shape ((profile mkTypes).scheme.isabelleValues (batch ht) ((world ht).runtimeAt (before ht))) =
      injections ht :=
  (congrArg (present mk_shape) (Scheme.isabelle_compile _ (data ht) (vec ht) (body ht))).trans (Proofs.native ht)

end Silmaril.Logic.Lem.Numeric.Indexed
