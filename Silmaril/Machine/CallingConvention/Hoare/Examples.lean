module

public import Silmaril.Machine.CallingConvention.Hoare.Example
import Silmaril.Proofs.Machine.CallingConvention.Hoare.Example

/-! # A typed call and its continuation, with negative ABI tests -/

public section

namespace Silmaril.Machine.CallingConvention.Hoare.Example

open Silmaril.Logic.Hoare
open Typed

/-- The stack link exists even for input zero. -/
theorem entry (n : Nat) : Entry cc view policy (ghost n) (initial n) :=
  Proofs.Machine.CallingConvention.Hoare.Example.entry n

/-- The result refers to the argument before the register was overwritten. -/
theorem total_increment (n : Nat) : Plain.TotalCorrectness L (callers n) increment spec :=
  Proofs.Machine.CallingConvention.Hoare.Example.total_increment n

/-- Use the function contract to verify the sequel. The final
postcondition compares the result and saved register with the original entry. -/
theorem total_followed (n : Nat) :
    TotalCorrectness M.logic (C.pre (i := ()) (ghost n)) (followed increment) after :=
  Proofs.Machine.CallingConvention.Hoare.Example.total_followed n

/-- Start before the caller prepares its argument and pushes the
return link. The final post refers to that earlier caller state. -/
theorem total_fromCaller (n : Nat) :
    TotalCorrectness M.logic ({callerState n} : Set State) fromCaller callerPost :=
  Proofs.Machine.CallingConvention.Hoare.Example.total_fromCaller n

/-- No postcondition can excuse jumping to the corrupted temporary. -/
theorem wrong_pc (n : Nat) (q : Caller → Output → Prop) :
    ¬ Plain.PartialCorrectness L (callers n) corruptLink q :=
  Proofs.Machine.CallingConvention.Hoare.Example.wrong_pc n q

/-- No postcondition can excuse changing a callee-saved register. -/
theorem changed_saved (n : Nat) (q : Caller → Output → Prop) :
    ¬ Plain.PartialCorrectness L (callers n) corruptSaved q :=
  Proofs.Machine.CallingConvention.Hoare.Example.changed_saved n q

/-- An admitted early exit can satisfy total correctness. -/
theorem total_error (n k : Nat) :
    Plain.TotalCorrectness L (callers n) (raise (error k)) (fun _ z => z = .inr (error k)) :=
  Proofs.Machine.CallingConvention.Hoare.Example.total_error n k

/-- The same exit row contains a forbidden label. -/
theorem forbidden_cancel (n : Nat) (q : Caller → Output → Prop) :
    ¬ Plain.PartialCorrectness L (callers n) (raise cancel) q :=
  Proofs.Machine.CallingConvention.Hoare.Example.forbidden_cancel n q

/-- Every early exit bypasses the epilogue and the caller continuation. -/
theorem escapes_bypass (e : Escape) (x : State) :
    (followed (raise e)).run x = .done (.inr e) :=
  Proofs.Machine.CallingConvention.Hoare.Example.escapes_bypass e x

/-- The descriptor sanity checks alone do not imply caller alignment. -/
theorem alignment_counterexample :
    misaligned.WellFormed ∧ misaligned.EntryAligned 20 ∧ ¬misaligned.CallAligned (20 + misaligned.linkSize) :=
  Proofs.Machine.CallingConvention.Hoare.Example.alignment_counterexample

example : Transport.Exact (refinement algebra M.eval cc view policy) :=
  exact_refinement _ _ _ _ _

example (n : Nat) : ghost n ∈ (show Set Caller from Plain.wp L increment spec) :=
  total_iff_le_wp.mp (total_increment n) rfl

end Silmaril.Machine.CallingConvention.Hoare.Example
