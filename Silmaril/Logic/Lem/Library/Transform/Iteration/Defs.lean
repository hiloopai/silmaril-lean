module

public import Silmaril.Logic.Lem.Recursion.Iteration.Sets.Thms
import all Silmaril.Logic.Lem.Recursion.Iteration.Sets.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The Set.lfp migration binding on the original Set_extra iteration

Excerpt of library/transform.lem from Lem 3802cb0. See NOTICES/Lem/LICENSE.
The facade exposes just the modules required by this binding.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Transform.Iteration
open Core Shallow Recursion.Iteration
set_option maxRecDepth 60000

def files := lem_files% [
  "pervasives_extra.lem" => "include import Basic_classes Set Set_extra",
  "transform.lem" => "include import Pervasives_extra

module Set = struct
  include Set
  include Set_extra   (* include the new set module *)

  val lfp : forall 'a. SetType 'a => set 'a -> (set 'a -> set 'a) -> set 'a
  let lem_transform lfp x f = Set_extra.leastFixedPointUnbounded f x
end"]

noncomputable section

variable (isa : Bool)

def linked := files.resume (Sets.project isa) (by cases isa <;> lem_rfl)

theorem linked_ok : Standard.linkAfter (Sets.project isa) _ = .ok (linked isa) :=
  files.resume_ok (Sets.project isa) (by cases isa <;> lem_rfl)

abbrev scheme : Scheme := ⟨1, .arr .bool (.arr Sets.state (.arr (.arr Sets.state Sets.state) Sets.state))⟩

def aliasRef := (value? (linked isa).development ["Transform", "Set", "lfp"] scheme).get (by cases isa <;> lem_rfl)
def original := (value? (linked isa).development (Sets.key .unbounded) (Sets.scheme .unbounded)).get
  (by cases isa <;> lem_rfl)

attribute [local irreducible] linked aliasRef original Sets.project

abbrev world := (linked isa).development.world

def model : Interpretation (world isa).frag :=
  ⟨(linked isa).prepared.types, (world isa).runtimeAt (linked isa).development.files.extension.types_eq⟩

variable {n : Nat} (τ : Fin 1 → Ty n)

def legacy : Term (world isa).frag Fin.elim0 (scheme.body.subst τ) :=
  .global ⟨scheme, (aliasRef isa).symbol, τ⟩

/-- Keep the dictionary and exchange the two ordinary arguments. -/
def reordered : Term (world isa).frag Fin.elim0 (scheme.body.subst τ) :=
  let r : Ref (world isa).frag n := ⟨Sets.scheme .unbounded, (original isa).symbol, τ⟩
  .lam (.lam (.lam (.app (.app (.app (.global r) (.var 2)) (.var 0)) (.var 1))))

end
end Silmaril.Logic.Lem.Library.Transform.Iteration
