module

public import Silmaril.SSA.RARelease.Overwrite.Thms

/-! Public clients with a common continuation and a closed Boolean test. -/

@[expose] public section

namespace SSA.RARelease.Overwrite.Examples

open Traces

/-- Publish a flag at another key after the replacement. -/
theorem flag (v w : Bool) :
    Incl (seq (write (n := 2) 0 w) fun _ => write 1 true)
      (seq (twice 0 v w) fun _ => write 1 true) :=
  seq_mono (absorb 0 v w) fun _ _ _ h => h

/-- On one key even merging two identical releases fails for exact stores. -/
theorem duplicate :
    Incl (write (n := 1) 0 true) (twice 0 true true) ∧
    ¬ (raW ℕ Bool).Refines (emit (n := 1) () [(0, true)])
      (emit (n := 1) () [(0, true), (0, true)]) (RADKL.compatible 1 Bool) :=
  ⟨absorb 0 true true, (separation (n := 1) 0 true true).2.2.2⟩

end SSA.RARelease.Overwrite.Examples
