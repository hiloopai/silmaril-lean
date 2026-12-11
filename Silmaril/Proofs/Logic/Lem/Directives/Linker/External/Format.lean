module

public import Silmaril.Logic.Lem.Directives.Linker.External.Format

public section
namespace Silmaril.Logic.Lem.Directives.Linker.External.Format.Proofs

theorem segments (cs : List Char) : Segments cs (split cs) := by
  fun_induction split cs
  · exact .empty
  · exact .last _
  · rename_i x y zs h a rest eq ih
    rw [eq] at ih
    obtain ⟨rfl, rfl⟩ := h
    exact .hole ih
  · rename_i x y zs h a rest eq ih
    rw [eq] at ih
    exact .literal h ih

theorem specified {cs parts} (h : Segments cs parts) : split cs = parts := by
  induction h with
  | empty | last => rfl
  | hole _ ih => simp [split, ih]
  | literal h _ ih => simp [split, ih, h]

end Silmaril.Logic.Lem.Directives.Linker.External.Format.Proofs
