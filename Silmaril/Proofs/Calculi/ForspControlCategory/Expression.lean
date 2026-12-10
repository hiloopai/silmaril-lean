module

public import Silmaril.Calculi.ForspControlCategory.Ports.Thms
public import Silmaril.Calculi.ForspElgot.Relational.Thms

/-! # Extracting the unique stack head of each successful output -/

public section
namespace Silmaril.Calculi.ForspControlCategory.Proofs

open ForspControl ForspElgot
open scoped Elgot.Nondet

variable {α Φ W : Type} {rel : Spec α Φ W} {m n : Nat} {xs : Code α Φ}
  {p : Program α Φ} {f : Arrow α W m n} {v : Object α Φ} {out : Store α Φ W}

theorem expression (hp : Realizes rel p f) (i : Port α W m) :
    (.ok v, out) ∈ₘ (denoteValue rules (relational rel) p.body).run.run (frame xs i) ↔
      ∃ j, (i, j) ∈ f.rel ∧ v = box (transfer j.1.val j.2.1) ∧ out = ⟨library, xs, j.2.2⟩ := by
  rw [mem_denoteValue]
  constructor
  · rintro ⟨(_ | st), run, eq⟩
    · cases eq
    · obtain ⟨j, hj, rfl⟩ := (hp xs i st).mp (ForspTyped.Partial.adequacy.mpr run)
      obtain ⟨head, tail⟩ := Prod.mk.inj eq
      exact ⟨j, hj, Except.ok.inj head, tail⟩
  · rintro ⟨j, hj, rfl, rfl⟩
    exact ⟨.ok (frame xs j), ForspTyped.Partial.adequacy.mp ((hp xs i _).mpr ⟨j, hj, rfl⟩), rfl⟩

end Silmaril.Calculi.ForspControlCategory.Proofs
