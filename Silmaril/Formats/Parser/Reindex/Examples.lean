module

import Silmaril.Formats.Parser.Reindex.Thms

/-! A genuinely relational carrier arrow, outside `Formats.Transport`: a natural
number is read as both integers of that magnitude.  The arrow is not the graph
of a partial function, so it is neither a decoder nor a converse encoder. -/

namespace Silmaril.Formats.Parser.ParseAST

/-- Read `n` as `n` and as `-n`. -/
def signed : ParseAST Nat Int := fun n z => z.natAbs = n

/-- `signed` is ambiguous: it is not a partial function. -/
example : ¬ Functional signed := fun h => by
  have := @h 1 1 (-1) (by simp [signed]) (by simp [signed])
  omega

/-- The absolute value as an integer format fits `signed`: every integer is read,
and integers of equal magnitude parse alike. -/
example : Fits signed (fun (z : Int) (n : Nat) => n = z.natAbs) :=
  ⟨fun z _ _ => ⟨z.natAbs, by simp [signed]⟩, fun _ _ _ h ⟨_, h₁, h₂⟩ => by
    simp only [signed] at h₁ h₂
    exact h.trans (h₁.trans h₂.symm)⟩

/-- The identity integer format does not fit: `1` and `-1` share the source `1`. -/
example : ¬ Saturated signed (fun (z a : Int) => a = z) := fun h => by
  have := h (s := 1) (s' := -1) (a := 1) rfl ⟨1, by simp [signed], by simp [signed]⟩
  omega

/-- After reindexing, the identity format is ambiguous: `1` parses to `1` and `-1`. -/
example : pull signed (fun (z a : Int) => a = z) 1 1 ∧ pull signed (fun (z a : Int) => a = z) 1 (-1) :=
  ⟨⟨1, by simp [signed], rfl⟩, ⟨-1, by simp [signed], rfl⟩⟩

end Silmaril.Formats.Parser.ParseAST
