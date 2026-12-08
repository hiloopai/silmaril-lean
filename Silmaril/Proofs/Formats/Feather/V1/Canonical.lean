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

end Silmaril.Proofs.Formats.Feather.V1.Canonical
