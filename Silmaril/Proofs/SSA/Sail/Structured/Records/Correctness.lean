module

public import Silmaril.SSA.Sail.Structured.Records.Defs

public section

namespace Silmaril.Proofs.Sail.Structured.Records

open Silmaril.Sail.Structured.Records

theorem checkLabels_iff (l : Layout) (labels : List String) :
    l.checkLabels labels = true ↔
      labels.Nodup ∧ ∀ key, key ∈ labels ↔ key ∈ l.labels := by
  rw [Layout.checkLabels, List.isPerm_iff]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr l.unique, fun _ => h.mem_iff⟩
  · rintro ⟨unique, same⟩
    exact (List.perm_ext_iff_of_nodup unique l.unique).mpr same

variable {K : Type} {s : Schema K} {V : K → Type}

theorem replaces_iff (r r' : Record s V) (f : Field s.layout) (v : V (s.code f)) :
    r.Replaces f v r' ↔ r' = r.set f v := by
  constructor
  · rintro ⟨hit, others⟩
    apply congrArg Record.mk
    funext g
    by_cases h : f = g
    · subst g
      simpa [Record.set] using hit
    · simpa [Record.set, h] using others g (Ne.symm h)
  · rintro rfl
    exact ⟨by simp [Record.set], fun g h => by simp [Record.set, Ne.symm h]⟩

theorem embed_set {p : PrimitiveSchema K} (r : Record p V)
    (f : Field p.layout) (v : V (p.code f)) :
    (r.set f v).embed = r.embed.set f (.scalar v) := by
  apply (replaces_iff _ _ _ _).mp
  obtain ⟨hit, others⟩ := (replaces_iff r (r.set f v) f v).mpr rfl
  exact ⟨congrArg Value.scalar hit, fun g h => congrArg Value.scalar (others g h)⟩

end Silmaril.Proofs.Sail.Structured.Records
