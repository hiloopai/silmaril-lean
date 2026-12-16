module

public import Silmaril.SSA.SSAClosure.Examples.Defs
import Silmaril.Proofs.SSA.SSAClosure.Examples

/-! # An escaping, recursively captured continuation -/

public section

namespace SSA.Closure.Examples

/-- The three-site table imposes no bound on environment depth. -/
theorem chain_depth (s n : Nat) : depth (chain s n) = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [chain, depth, Nat.zero_max]; exact congrArg Nat.succ ih

/-- Every terminating run returns the first capture. Such a run exists
for every initial depth. -/
theorem saved_value (s n : Nat) : program.results machine (((), s), n) = {s} :=
  Proofs.saved_value s n

theorem compiled_value (s n : Nat) :
    machine.model.interpL program.strict.domRegion.direct (((), s), n) = {Sum.inr s} :=
  (program.dominator_results machine (((), s), n)).trans
    ((congrArg (fun xs => Sum.inr '' xs) (saved_value s n)).trans Set.image_singleton)

end SSA.Closure.Examples
