module

public import Silmaril.Calculi.ForspControlCategory.Normalized.Examples.Defs

/-! # Finite outputs, equations and exact logs of a compiled poll -/

public section
namespace Silmaril.Calculi.ForspControlCategory.Normalized.Examples

open Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat
open Normalization Normalization.Institution Normalization.Examples
open TraceAdequacy.Examples (Log logger result word back stop)
open ForspControl (rules library box transfer Code)

variable (xs : Code Unit Unit)

example : compile? counter.opcode poll port.exits port.names port.context = some polling :=
  accepted counter.opcode admitted

-- Even an unused block can prevent elaboration of the whole graph.
example : (compile? (A := Unit) counter.opcode { spin with blocks := spin.blocks ++
      [(⟨true⟩, ⟨⟨true⟩, .let1 ⟨false⟩ (.abort .unit) (.term (.br ⟨false⟩ .unit))⟩)] }
    port.exits port.names port.context).isNone = true := by decide

/-- A single poll leaves the input bit unchanged. -/
theorem immediate :
    ∃ n, Forsp.Runs rules (machine clockModel) n
      (polling.start ⟨library, box (.pair .unit (.inl .unit)) :: xs, 0⟩)
      (.done ⟨library, box (transfer 0 (.inl .unit)) :: xs, 1⟩) := by
  apply (rtl_runs counter (M := clockModel) (spec_exact (input := fun _ => .unit))
    admitted initial xs ⟨0⟩ 0 (.inl .unit) ⟨1⟩).mpr
  rw [normalize_op]; exact Normalization.Examples.immediate

/-- Arbitrarily long finite runs from the same start overwrite the bit. -/
theorem overwritten (k : Nat) :
    ∃ n, Forsp.Runs rules (machine clockModel) n
      (polling.start ⟨library, box (.pair .unit (.inl .unit)) :: xs, 0⟩)
      (.done ⟨library, box (transfer 0 (.inr .unit)) :: xs, k + 2⟩) := by
  apply (rtl_runs counter (M := clockModel) (spec_exact (input := fun _ => .unit))
    admitted initial xs ⟨0⟩ 0 (.inr .unit) ⟨k + 2⟩).mpr
  rw [normalize_op]; exact Normalization.Examples.overwritten k

theorem blocked_equation : (model port counter (machine blocked)).Sat (.eq polling looping) :=
  (sat_arrow counter (M := blocked) (spec_exact (input := fun _ => .unit)) admitted spinning).mpr
    blocked_eq_spin

theorem clock_separates : ¬ (model port counter (machine clockModel)).Sat (.eq polling looping) :=
  fun h => clock_distinguishes
    ((sat_arrow counter (M := clockModel) (spec_exact (input := fun _ => .unit)) admitted spinning).mp h)

theorem spin_refines : (model port counter (machine clockModel)).Sat (.le looping polling) := by
  apply (sat_le counter (M := clockModel) (spec_exact (input := fun _ => .unit)) spinning admitted).mpr
  change ∀ ρ, refines (rtlOp Counter spinning clockModel ρ) (rtlOp Counter admitted clockModel ρ)
  intro ρ; rw [normalize_op, no_exit]; exact fun _ _ _ _ h => h.elim

/-- The same program records precisely zero or more back edges followed
by a stop. The result changes on the first back edge. -/
theorem log_words (k : Nat) (x : Value (Atoms Sorts)) (w : Log) :
    (∃ n, Forsp.Runs rules logging n (polling.start (letters.start 1 (fields port initial) xs 1))
      (.done (letters.finish xs k x w))) ↔ ∃ j, (k, x) = result j ∧ w = word j := by
  refine (log_runs letters logger (spec_exact (input := fun _ => .unit)) admitted initial xs k x w).trans ?_
  rw [TraceAdequacy.normalize_op]
  exact TraceAdequacy.Examples.exact_words (k, x) w

theorem no_reversed_log (k : Nat) (x : Value (Atoms Sorts)) :
    ¬ ∃ n, Forsp.Runs rules logging n (polling.start (letters.start 1 (fields port initial) xs 1))
      (.done (letters.finish xs k x (stop * back))) := by
  rw [log_words]
  rintro ⟨j, _, swapped⟩
  exact TraceAdequacy.Examples.no_swapped_word j swapped

open Silmaril.Semantics.NondeterministicTrace

/-- Any admitted replacement satisfying the Forsp poll equation has the
same exact language of finite mutable returns and logged back edges. -/
theorem replacement_words (a : Entry.RTL sig port)
    (eq : (model port letters logging).Sat (.eq (translateRTL letters.opcode a) polling))
    (v : Result Sorts) (w : Log) :
    (v, w) ∈ TraceAdequacy.sourcePaths (TraceView.finite Log) (TraceAdequacy.logFailure Log)
      a logger initial .unit ↔ ∃ j, v = result j ∧ w = word j := by
  rw [(sat_embedded_paths letters (TraceView.finite Log) (TraceAdequacy.logFailure Log)
    Silmaril.Elgot.WriterT.stateEmbedding logger spec_exact a admitted).mp eq, TraceAdequacy.source_adequacy]
  exact TraceAdequacy.Examples.least_words v w

end Silmaril.Calculi.ForspControlCategory.Normalized.Examples
