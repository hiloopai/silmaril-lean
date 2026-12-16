module

public import Silmaril.SSA.SSAClosurePaths.Infinite.Defs
import Silmaril.Proofs.SSA.SSAClosurePaths.Infinite

/-! # Adequacy on infinite streams and individual transfers -/

public section

namespace SSA.Closure.Paths.Machine

variable {M : Schema} {I : Runtime M} {A Z : Type} (g : Machine I A Z) (a : A) (t : Tape I)

/-- A consistent stream of enabled actions produces a single path of
completed transitions, even without finite branching or determinism. -/
theorem path_iff : g.Path a t ↔ Along (g.run a) t :=
  ⟨Proofs.path_along g a, Proofs.along_path g a t⟩

theorem forever_iff : g.Forever a ↔ ∃ s, g.Path a s :=
  Proofs.forever_path g a

/-- A productive stream cannot remain inside one finite activation. -/
theorem split_step (h : Along (g.run a) t) :
    ∃ b w s, g.Step a w b ∧ t = Stream'.appendStream' w (Stream'.cons none s) ∧ Along (g.run b) s :=
  Proofs.split_step g a h

end SSA.Closure.Paths.Machine
