module

public import Silmaril.Calculi.Forth.Control.Normalized.Examples.Defs

/-! # Typed poll, nondeterministic overwrites, failure and ordered effects -/

public section
namespace Silmaril.Calculi.Forth.Control.Normalized.Examples

open Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat
open Normalization Normalization.Institution Normalization.Examples
open ForspControlCategory.Normalized (fields)
open ForspControlCategory.Normalized.Examples (counter letters)
open TraceAdequacy.Examples (Log logger result word back stop)

variable (xs : List (Cell Unit))

theorem compiles : compile? counter.opcode poll port.exits port.names port.context = some polling :=
  accepted counter.opcode admitted

/-- An invalid block prevents elaboration even if unreachable. -/
theorem rejected : (compile? (A := Unit) counter.opcode { spin with blocks := spin.blocks ++
      [(⟨true⟩, ⟨⟨true⟩, .let1 ⟨false⟩ (.abort .unit) (.term (.br ⟨false⟩ .unit))⟩)] }
    port.exits port.names port.context).isNone = true := by decide

/-- Nondeterministic paths can stop immediately or overwrite the bit. -/
theorem immediate :
    Effects.Exec rules (machine clockModel) (.start polling (.val (.pair .unit (.inl .unit)) :: xs) 0)
      (.ok ⟨.jump 0 (.inl .unit) :: xs, 1⟩) := by
  apply (rtl_runs counter (M := clockModel) (spec_exact (input := fun _ => .unit))
    admitted initial xs ⟨0⟩ 0 (.inl .unit) ⟨1⟩).mpr
  rw [normalize_op]; exact Normalization.Examples.immediate

theorem overwritten (k : Nat) :
    Denotation.Returns (machine clockModel)
      (Denotation.tree rules (.start polling (.val (.pair .unit (.inl .unit)) :: xs) 0))
      (.ok ⟨.jump 0 (.inr .unit) :: xs, k + 2⟩) := by
  apply Denotation.returns_iff.mpr
  apply (rtl_runs counter (M := clockModel) spec_exact admitted initial xs ⟨0⟩ 0 (.inr .unit) ⟨k + 2⟩).mpr
  rw [normalize_op]; exact Normalization.Examples.overwritten k

/-- A separate SSA stage consumes the transfer and wraps its payload. -/
theorem handoff :
    Effects.Exec rules (machine clockModel)
      (.start (polling ++ compile (fun _ : Fin 1 => .br 2 (.inr (.var 0))))
        (.val (.pair .unit (.inl .unit)) :: xs) 0) (.ok ⟨.jump 2 (.inr (.inl .unit)) :: xs, 1⟩) := by
  refine (exec_append ..).mpr ⟨_, immediate xs, ?_⟩
  exact (compile_at spec_exact _ (0 : Fin 1)).mpr (.br (.inr .var))

theorem blocked_equation :
    (model counter (machine blocked)).Sat (observation port counter) (.eq polling looping) :=
  (sat_arrow counter (M := blocked) (spec_exact (input := fun _ => .unit)) admitted spinning).mpr blocked_eq_spin

theorem clock_separates :
    ¬ (model counter (machine clockModel)).Sat (observation port counter) (.eq polling looping) :=
  fun h => clock_distinguishes
    ((sat_arrow counter (M := clockModel) (spec_exact (input := fun _ => .unit)) admitted spinning).mp h)

theorem spin_refines :
    (model counter (machine clockModel)).Sat (observation port counter) (.le looping polling) := by
  apply (sat_le counter (M := clockModel) (spec_exact (input := fun _ => .unit)) spinning admitted).mpr
  change ∀ ρ, ForspControlCategory.Normalized.refines (rtlOp Counter spinning clockModel ρ) _
  intro ρ; rw [normalize_op, no_exit]; exact fun _ _ _ _ h => h.elim

/-- Zero or more back edges followed by a stop, with one possible result for each word. -/
theorem log_words (k : Nat) (x : Value (Atoms Sorts)) (w : Log) :
    Effects.Exec rules logging (.start polling (.val (letters.packet 1 (fields port initial)) :: xs) (letters.world 1))
      (.ok ⟨.jump k (letters.value x) :: xs, letters.world w⟩) ↔ ∃ j, (k, x) = result j ∧ w = word j := by
  refine (log_runs letters logger (spec_exact (input := fun _ => .unit)) admitted initial xs k x w).trans ?_
  rw [TraceAdequacy.normalize_op]
  exact TraceAdequacy.Examples.exact_words (k, x) w

theorem no_reversed_log (k : Nat) (x : Value (Atoms Sorts)) :
    ¬ Effects.Exec rules logging (.start polling (.val (letters.packet 1 (fields port initial)) :: xs) (letters.world 1))
      (.ok ⟨.jump k (letters.value x) :: xs, letters.world (stop * back)⟩) := by
  rw [log_words]
  rintro ⟨j, _, swapped⟩
  exact TraceAdequacy.Examples.no_swapped_word j swapped

/-- A replacement satisfying the poll equation gives the same successful
stores in a caller that may use the entire log. -/
theorem replacement (a : Entry.RTL sig port)
    (eq : (model letters logging).Sat (observation port letters) (.eq (translateRTL letters.opcode a) polling))
    (q : Program Unit Unit) (out : Store Unit (FreeMonoid Bool)) :
    Effects.Exec rules logging (.start (translateRTL letters.opcode a ++ q)
      (.val (letters.packet 1 (fields port initial)) :: xs) (letters.world 1)) (.ok out) ↔
    Effects.Exec rules logging (.start (polling ++ q)
      (.val (letters.packet 1 (fields port initial)) :: xs) (letters.world 1)) (.ok out) :=
  (sat_eq_context letters (M := ForspControlCategory.Normalized.embed Silmaril.Elgot.WriterT.stateEmbedding logger)
    spec_exact a admitted).mp eq initial xs 1 q out

end Silmaril.Calculi.Forth.Control.Normalized.Examples
