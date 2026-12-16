module

import Silmaril.Logic.Hoare.Bundle.Thms
import Silmaril.Logic.Hoare.Implementation.Examples

/-! # Single functions, selected slots and independently interpreted images -/

namespace Silmaril.Logic.Hoare.Bundle.Examples

open Implementation.Example Transport

private def requests := calls spec.logic (id : Nat → Nat)
  (fun _ => Set.univ) (fun n (x y : Nat) => y = x + n)

private instance : Valid requests := ⟨spec_total⟩

-- Use the existing refinements through one-function objects and then images.
example : Valid (fun n => (requests n).map (T := System.of images.logic) implementation) :=
  (inferInstance : Valid requests).map (T := System.of images.logic) implementation

-- One table with two advertised entries and a looping neighbor.
private def pick (k : Bool) : Selected :=
  ⟨if k then 2 else 0, [[.add 3, .ret], [.loop], [.add 7, .ret]]⟩

private def slots := calls images.logic pick (fun _ => Set.univ)
  (fun k => contract (if k then 7 else 3))

private instance : Valid slots :=
  ⟨fun k => selected_total (by cases k <;> rfl)⟩

-- Alias the two keys. Both saved-state equalities in `contract` survive.
example (rename : String → Bool) : Valid (slots ∘ rename) :=
  (inferInstance : Valid slots).rekey rename

end Silmaril.Logic.Hoare.Bundle.Examples
