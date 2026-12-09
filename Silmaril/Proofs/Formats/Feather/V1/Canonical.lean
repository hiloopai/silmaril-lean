module

public import Silmaril.Formats.Feather.V1.Canonical.Defs
import Silmaril.Formats.Feather.V1.Physical.Thms
import Silmaril.Formats.Feather.V1.Category.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Feather.V1.Canonical

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
open Silmaril.Formats.Feather.V1.Canonical

theorem bindOk {ε α β : Type} {x : Except ε α} {next : α → Except ε β} {b : β} :
    (x >>= next) = .ok b ↔ ∃ a, x = .ok a ∧ next a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem mapError_ok {ε ε' α : Type} {x : Except ε α} {f : ε → ε'} {a : α} :
    x.mapError f = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

theorem zeroPadded_sound {input : KBytes} {buffer : Nat × Nat}
    (checked : zeroPadded input buffer = true) : ZeroPadded input buffer := by
  intro index low high
  simp only [zeroPadded, List.all_eq_true, List.mem_range, beq_iff_eq] at checked
  have := checked (index - buffer.2) (by omega)
  rwa [show buffer.1 + buffer.2 + (index - buffer.2) = buffer.1 + index by omega] at this

theorem checkPadding_sound {input : KBytes} :
    ∀ {buffers : List (Nat × Nat)} {u : Unit}, checkPadding input buffers = .ok u →
      ∀ buffer ∈ buffers, ZeroPadded input buffer
  | [], _, _ => by simp
  | buffer :: buffers, u, checked => by
    simp only [checkPadding] at checked
    split at checked
    · rename_i padded
      intro other member
      rcases List.mem_cons.mp member with rfl | rest
      · exact zeroPadded_sound padded
      · exact checkPadding_sound checked other rest
    · cases checked

theorem readFile_sound {input : KBytes} {framing : LegacyFraming input}
    {observation : List Physical.PhysicalColumn}
    (read : Canonical.readFile framing = .ok observation) :
    ∃ table cells, Canonical.Wire framing table cells observation := by
  simp only [Canonical.readFile, bindOk, mapError_ok] at read
  obtain ⟨⟨table, kinds⟩, hMeta, u, hHeader, cells, hCells, u', hPadding, hResult⟩ := read
  have header : input.read 4 4 = 0 := by
    unfold Canonical.ensure at hHeader; split at hHeader <;> simp_all
  simp only [pure, Except.pure, Except.ok.injEq] at hResult
  subst hResult
  obtain ⟨layout, hKinds⟩ := Physical.checkColumns_sound hCells
  refine ⟨table, cells, ⟨?_, header, layout, rfl⟩, ?_⟩
  · rw [hKinds]; exact Category.readMetadata_sound hMeta
  · rw [hKinds]; exact checkPadding_sound hPadding

theorem zeroPadded_complete {input : KBytes} {buffer : Nat × Nat}
    (padded : ZeroPadded input buffer) : zeroPadded input buffer = true := by
  simp only [zeroPadded, List.all_eq_true, List.mem_range, beq_iff_eq]
  intro k hk
  have := padded (buffer.2 + k) (by omega) (by omega)
  rwa [show buffer.1 + (buffer.2 + k) = buffer.1 + buffer.2 + k by omega] at this

/-- Every canonical witness passes the padding check on the reader's metadata:
the metadata reader is complete, so it returns this witness's table. -/
theorem paddingChecked_of_wire {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List Physical.Cells} {observation : List Physical.PhysicalColumn}
    (wire : Canonical.Wire framing table cells observation) : paddingChecked framing = true := by
  unfold paddingChecked
  rw [Category.readMetadata_complete wire.physical.metadata]
  simp only [List.all_eq_true]
  intro buffer member
  exact zeroPadded_complete (wire.padding buffer member)

end Silmaril.Proofs.Formats.Feather.V1.Canonical
