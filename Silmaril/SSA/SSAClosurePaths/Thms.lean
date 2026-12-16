module

public import Silmaril.SSA.SSAClosurePaths.Graph.Thms
public import Silmaril.SSA.SSAClosurePaths.Source.Thms
public import Silmaril.SSA.SSAClosurePaths.Infinite.Thms

/-!
# Infinite paths of the ordinary closure compiler

The graph machine reads the exact `Ord.Prog` with its erasure derivation.
See `docs/projects/compilers/ssa-closure-paths.md` for the observation model.
-/

public section

namespace SSA.Closure.Program

open Paths

variable {M : Schema} {Γ : Ctx M.sig} {R : M.T} (P : Program M Γ R)
  (I : Runtime M) (γ : I.ctx Γ)

/-- All finite prefixes agree, including the next invocation before its
reply. The source schedule counts the compiler's administrative jumps. -/
theorem ordinary_schedule :
    (Graph.compiled I P).run (Graph.entry I P γ) = (Source.machine I P γ).run none :=
  (Graph.compiled_run I P γ).trans (Source.lexical_run I P γ)

/-- Preserve and reflect each infinite ordered sequence of jumps and
completed effects. A source step may span several ordinary graph edges. -/
theorem ordinary_path_iff (t : Tape I) :
    (Graph.compiled I P).Path (Graph.entry I P γ) t ↔ (Source.machine I P γ).Path none t := by
  rw [Machine.path_iff, Machine.path_iff, P.ordinary_schedule]

/-- Quantify over every finite prefix of the effect history. No infinite
list of effects is required when a tail of the path is silent. -/
theorem ordinary_history_iff (H : Nat → List (Event I)) :
    (∃ t, (Graph.compiled I P).Path (Graph.entry I P γ) t ∧ history t = H) ↔
      ∃ t, (Source.machine I P γ).Path none t ∧ history t = H := by
  simp only [P.ordinary_path_iff]

/-- Exactly the original, unscheduled CPS predicate of infinitely many
completed calls. Primitive divergence does not supply a successor. -/
theorem ordinary_infinite_iff :
    (Graph.compiled I P).Forever (Graph.entry I P γ) ↔ P.Infinite I γ := by
  rw [← Source.forever_iff, Machine.forever_iff, Machine.forever_iff]
  exact exists_congr (P.ordinary_path_iff I γ)

end SSA.Closure.Program
