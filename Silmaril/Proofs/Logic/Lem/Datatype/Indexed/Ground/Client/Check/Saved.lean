module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Saved

/-! # Recover the syntactic translation from a successful definition check -/

public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Proofs
open Elaboration

theorem generated {w v : World} {n} (ids : Names w.types v.types n) (go : Translator (w := w) (v := v) ids)
    (k : Key) (a : Shape n) (c : Certificate w v k (a.types ids.maps))
    (h : checkSavedWith? ids go k a = some c) :
    GeneratedBy ids go a c.src.body.erase c.dst.body.erase := by
  simp only [checkSavedWith?, bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨x, s⟩, _, ⟨y, t⟩, _, h⟩ := h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨p, _, rfl⟩ := h
    simpa only [Saved.erase_move] using p.down
  · contradiction

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Proofs
