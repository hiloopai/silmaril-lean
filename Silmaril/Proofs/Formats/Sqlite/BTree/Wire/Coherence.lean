module

public import Silmaril.Formats.Sqlite.BTree.Wire.Defs

public section
namespace Silmaril.Proofs.Formats.Sqlite.BTree.Wire

open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.BTree.Wire

theorem readPage?_coherent {page : File.View} {usableSize number : Nat} {view : PageView}
    (h : readPage? page usableSize number = some view) : view.coherentOk = true := by
  unfold readPage? at h
  cases hp : readPageUnchecked? page usableSize number with
  | none => simp [hp] at h
  | some found =>
      by_cases hc : found.coherentOk = true
      · simp [hp, hc] at h
        rw [← h]
        exact hc
      · simp [hp, hc] at h

end Silmaril.Proofs.Formats.Sqlite.BTree.Wire
