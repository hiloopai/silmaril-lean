module

public import Silmaril.Calculi.Forth.TypedInstitution.Open.Interpretation

public section
namespace Silmaril.Proofs.Calculi.Forth.TypedInstitution.OpenSystem

open CategoryTheory Silmaril.Calculi.Forth Silmaril.Calculi.Forth.TypedInstitution
open Silmaril.Calculi.Forth.TypedInstitution.OpenSystem

variable {T : Type} {X : Signature T} (m : Model X (sig (T := T))) {i o : Typed.Shape T}
  (a b : Arrow .general X i o)

theorem le_iff :
    m.Sat (operational T) ⟨i, o, .le a b⟩ ↔ (meaning m a).rel ⊆ (meaning m b).rel := by
  constructor
  · rintro h ⟨⟨s | ⟨e, s⟩, hs⟩, y⟩ ha
    · exact (ok_iff m b s hs y).mpr (h ((ok_iff m a s hs y).mp ha))
    · exact (error_iff m b e s hs y).mpr ((error_iff m a e s hs y).mp ha)
  · rintro h ⟨s, r⟩ ha
    let y : m.target.ReplyAt o := ⟨r, safe m a ha⟩
    exact (ok_iff m b s ha.1 y).mp (h ((ok_iff m a s ha.1 y).mpr ha))

theorem eq_iff :
    m.Sat (operational T) ⟨i, o, .eq a b⟩ ↔ meaning m a = meaning m b := by
  constructor
  · intro h
    apply RelCat.Hom.ext
    exact Set.Subset.antisymm ((le_iff m a b).mp h.subset) ((le_iff m b a).mp h.superset)
  · intro h
    exact Set.Subset.antisymm ((le_iff m a b).mpr (by rw [h])) ((le_iff m b a).mpr (by rw [h]))

end Silmaril.Proofs.Calculi.Forth.TypedInstitution.OpenSystem
