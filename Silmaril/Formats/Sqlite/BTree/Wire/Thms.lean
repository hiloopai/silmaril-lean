module

public import Silmaril.Formats.Sqlite.BTree.Wire.Defs

/-!
# Basic facts for SQLite b-tree wire page views

The executable reader in `Wire.Defs` filters unchecked page frames through
`PageView.coherentOk`.  These small public facts are the stable contract callers
need before layering tree ownership, integrity traversal, or VACUUM planning on
top: successful decoding yields coherent physical spans and has a pure
forgetful projection to the existing logical page AST. -/

public section
namespace Silmaril.Formats.Sqlite.BTree.Wire

/-- Successful page decoding has already passed the executable span/coherence check. -/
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

/-- Successful image-page decoding has already passed the executable span/coherence check. -/
theorem readImagePage?_coherent {image : File.Image} {number : Nat} {view : PageView}
    (h : readImagePage? image number = some view) : view.coherentOk = true := by
  unfold readImagePage? at h
  cases hp : image.page? number <;> simp [hp] at h
  exact readPage?_coherent h

/-- The relation to the logical AST is exactly the pure forgetful projection. -/
theorem PageView.forgets_forget (view : PageView) : view.Forgets view.forget := rfl

/-- A successfully decoded page has a logical projection. -/
theorem readPage?_has_projection {page : File.View} {usableSize number : Nat} {view : PageView}
    (_h : readPage? page usableSize number = some view) : ∃ logical, view.Forgets logical :=
  ⟨view.forget, view.forgets_forget⟩

end Silmaril.Formats.Sqlite.BTree.Wire
