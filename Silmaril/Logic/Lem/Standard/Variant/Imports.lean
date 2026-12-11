module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Datatype

/-! # Checked datatype installations and the common basis in the final frame -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Variant

open Core Elaboration Datatype
variable {t : Surface.Target} {ss : Sources} (d : Standard.Linked t ss)

/-- An installation job with an inductive member cannot be a scalar or
machine-word override. The path includes all enclosing modules. -/
def declaration? (path : Key) (names : List String) :
    Option {ds // Adapter.Declared d.prepared.groups d.development.world path ds ∧
      (Source.inductives ds).map (·.name.val) = names} :=
  d.development.files.jobs.attach.findSome? fun
    | ⟨.install scope ⟨_, .types ds⟩ _, job⟩ =>
      if ok : scope.path = path ∧ (Source.inductives ds).map (·.name.val) = names ∧ names ≠ [] then
        let src := ok.1 ▸ (d.development.install_origin job).1
        have has : Source.inductives ds ≠ [] := fun h => ok.2.2 (by rw [← ok.2.1, h]; rfl)
        some ⟨ds, d.datatypes src
          (by intro x c eq hk; cases hk; subst ds; exact has rfl)
          (by intro _ x eq; subst ds; unfold Library.Word.opaque?; split <;> first | rfl | exact (has rfl).elim),
          ok.2.1⟩
      else none
    | _ => none

def basis : @Pattern.Includes d.development.world.types _ _ d.development.world.runtime
    (Adapter.basis d.development.world.types).reference :=
  (VerifiedTargets.Emitted.datatypeInputs d).includes

end Silmaril.Logic.Lem.Standard.Variant
