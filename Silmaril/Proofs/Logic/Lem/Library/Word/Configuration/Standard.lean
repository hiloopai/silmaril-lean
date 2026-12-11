module

public import Silmaril.Logic.Lem.Standard.Thms

public section
namespace Silmaril.Logic.Lem.Library.Word.Configuration.Proofs

theorem singleton_fixed (n pos) (h : (fixed n pos).Valid [n]) :
    (Configuration.mk (fixed n pos) [n] h).profile = fixed n pos := by
  unfold Configuration.profile fixed
  congr 1
  funext i
  apply Bool.eq_iff_iff.mpr
  simp

theorem declared_iff (x : String) (w : Standard.Width) :
    Standard.declaredWidth? x = some w ↔ x = "ty" ++ toString w.val ∧ w.val ∈ widths := by
  have valid : (fixed w.val w.property).lookup x = some w.val ↔
      x = "ty" ++ toString w.val ∧ w.val ∈ widths := by simp [Profile.lookup_iff, fixed]
  rw [← valid]
  unfold Standard.declaredWidth?
  dsimp only
  constructor
  · split
    · simp [Option.bind_eq_some_iff, guard]
      intro h e
      cases e
      exact h
    · simp
  · intro h
    have eq : widthCandidate x = w.val := by
      unfold Profile.lookup at h
      simp [guard] at h
      grind
    simp [eq,w.property,h]

theorem prepare_selection {t fs q rr options p}
    (h : Standard.prepare t fs q rr options = .ok p) :
    p.size = ⟨Standard.wordSize fs, options.words?⟩ := by
  unfold Standard.prepare at h
  dsimp only at h
  split at h
  · cases h
  · unfold Except.bind at h
    split at h <;> try cases h
    dsimp only at h
    split at h
    · unfold Except.map at h
      split at h <;> cases h
      rfl
    · cases h

end Silmaril.Logic.Lem.Library.Word.Configuration.Proofs
