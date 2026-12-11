module

import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Closed.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Check both original Set iteration kernels in the reduced link -/

namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration
open scoped Shallow
set_option maxRecDepth 60000
set_option Elab.async false
noncomputable section

private def read {t ss} (d : Standard.Linked t ss) (k : Recursion.Iteration.Kind) :=
  check? d.development (standard d) (d.development.files.extension.types_eq.symm ▸ d.prepared.carriers) k

example (isa : Bool) (k : Recursion.Iteration.Kind) :
    (read (Recursion.Iteration.Sets.project isa) k).isSome := by cases isa <;> cases k <;> lem_rfl

private def double (n : Nat) := (2*n) % 5

example : ¬ (grow double 2 [1]).map double ⊆ grow double 2 [1] := by decide
example : (grow double 3 [1]).map double ⊆ grow double 3 [1] := by decide
example : 11 ∈ grow (2+·) 5 [1] := by decide
example : -3 ∈ grow Int.neg 1 [1,2,3] := by decide

end
end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration
