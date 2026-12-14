module

public import Silmaril.Calculi.Forth.TypedInstitution.Projection.Examples.Defs
public import Silmaril.Calculi.Forth.TypedInstitution.Projection.Named
public import Silmaril.Calculi.Forth.TypedInstitution.Open.Examples
import Silmaril.Proofs.Calculi.Forth.TypedInstitution.Projection.Examples

/-! Hiding the counter loses contextual equality. In the aborting
model the primitive contract determines all hidden fields. -/

public section
namespace Silmaril.Calculi.Forth.TypedInstitution.Projection.Examples

open Recursive.Examples

theorem equal_stacks : counter.Sat (OpenSystem.stackOnly Unit) ⟨_, _, .eq call mark⟩ :=
  Proofs.Calculi.Forth.TypedInstitution.Projection.Examples.equal_stacks

theorem unequal_stores : ¬ counter.Sat (OpenSystem.operational Unit) ⟨_, _, .eq call mark⟩ :=
  fun h => not_refinement ((Recursive.execution_iff identity concrete _).mpr h).subset

/-- An appended primitive distinguishes the stacks by reading the hidden counter. -/
theorem after_inspect :
    ¬ counter.Sat (OpenSystem.stackOnly Unit) ⟨_, _, .le (mark.seq inspect) (call.seq inspect)⟩ :=
  Proofs.Calculi.Forth.TypedInstitution.Projection.Examples.after_inspect

open TypedInstitution.Examples Typed.Examples

theorem named_equation :
    (equation.erase.map Institution.hidden).Holds (Dialect.namedAt linked equation.input) :=
  (Dialect.named_iff linked equation).mpr legal

/-- Although the world type is Nat, the policy allows just one live
world and fixes the store returned with each permitted fault. -/
theorem abort_reflects (s : Sentence .general small) :
    faulting.Sat (OpenSystem.stackOnly Kind) s ↔ faulting.Sat (OpenSystem.operational Kind) s :=
  OpenSystem.stackOnly_iff faulting (fun _ h _ k => h.trans k.symm)
    (fun _ _ h _ k => h.2.trans k.2.symm) s

theorem abort_visible :
    ¬ faulting.Sat (OpenSystem.stackOnly Kind) ⟨_, _, .le (dup.seq chooseSeven) pushSeven⟩ :=
  fun h => fault_not_refinement ((abort_reflects _).mp h)

end Silmaril.Calculi.Forth.TypedInstitution.Projection.Examples
