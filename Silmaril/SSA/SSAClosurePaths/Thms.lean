module

public import Silmaril.SSA.SSAClosurePaths.Graph.Thms
public import Silmaril.SSA.SSAClosurePaths.Source.Thms
public import Silmaril.SSA.SSAClosurePaths.Infinite.Thms
public import Silmaril.SSA.SSAClosurePaths.Finite.Thms
public import Silmaril.SSA.SSAClosurePaths.Progress.Thms
public import Silmaril.SSA.SSAClosurePaths.Effects.Thms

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

/-- Every infinite graph path splits into bounded segments ending at
genuine calls. Removing silent jumps in each gives the direct CPS log. -/
theorem ordinary_segments_iff (t : Tape I) :
    (Graph.compiled I P).Path (Graph.entry I P γ) t ↔
      ∃ x es, Source.Calls I P γ x es ∧ Source.Segments I P γ t x es :=
  (P.ordinary_path_iff I γ t).trans (Source.path_segments I P γ t)

/-- Every particular sequence of CPS calls and ordered replies has
an ordinary path with those very calls and replies at segment boundaries. -/
theorem ordinary_lift_calls {x es} (h : Source.Calls I P γ x es) :
    ∃ t, (Graph.compiled I P).Path (Graph.entry I P γ) t ∧ Source.Segments I P γ t x es := by
  obtain ⟨t, ht⟩ := Source.lift_calls I P γ h
  exact ⟨t, (P.ordinary_segments_iff I γ t).mpr ⟨x, es, h, ht⟩, ht⟩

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

/-- Match the exit or pending invocation even when no next transfer
is possible. The exact word includes every earlier completed response. -/
theorem ordinary_prefix_iff (w : Word I) (h : Head I (Target I [R])) :
    (Graph.compiled I P).Reaches (Graph.entry I P γ) w h ↔
      (Source.machine I P γ).Reaches none w h := by
  rw [Machine.reaches_iff, Machine.reaches_iff, P.ordinary_schedule]

variable (prim : List (Event I) → Query I → Prop)

theorem ordinary_external_iff :
    (Graph.compiled I P).External prim (Graph.entry I P γ) ↔
      (Source.machine I P γ).External prim none := by
  simp only [Machine.External, P.ordinary_prefix_iff]

/-- The internal and primitive alternatives need not be exclusive.
Failure to obtain a reply alone does not establish either one. -/
theorem ordinary_may_diverge_iff :
    (Graph.compiled I P).MayDiverge prim (Graph.entry I P γ) ↔
      P.Infinite I γ ∨ (Source.machine I P γ).External prim none := by
  rw [Machine.MayDiverge, P.ordinary_infinite_iff, P.ordinary_external_iff]

end SSA.Closure.Program
