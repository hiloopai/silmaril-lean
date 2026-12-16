module

public import Silmaril.Proofs.SSA.RARelease.Overwrite.Abstract
import Silmaril.Proofs.SSA.RARelease.Overwrite.Concrete
import Silmaril.Proofs.SSA.RARelease.Sequence.Law

/-! Among the ten rules, precisely Absorb can decrease the number of
messages written locally. Arbitrarily many other rewrites do not suffice. -/

@[expose] public section

namespace SSA.RARelease.Overwrite.Proofs

open RADKL Traces
variable {n : ℕ} {V X : Type} {s t : Trace n V} {i : Fin n} {v w : V}

theorem decrease_iff (step : All s t) (a : s.Valid) (b : t.Valid) :
    localCount t < localCount s ↔ Absorption s t := by
  constructor
  · intro lt
    rcases step with rule | h
    · exact (lt.ne (rule_count rule a).symm).elim
    cases h with
    | tighten _ _ _ fd fe _ _ _ _ _ _ => exact (lt.ne (tighten_count fd fe).symm).elim
    | absorb u d e fd fe fm nd ne dov => exact ⟨u, d, e, fd, fe, fm, nd, ne, dov, rfl, rfl⟩
    | dilute _ _ _ fd fe new dov _ => rw [dilute_count b fd fe new dov] at lt; omega
  · rintro ⟨u, d, e, fd, fe, fm, _, ne, dov, rfl, rfl⟩
    rw [absorb_count a fd fe fm ne dov]
    omega

private theorem without_bound {P : Traces.Beh n V X} {x : X} {k : ℕ}
    (r : Traces.Close Without P t x) (low : ∀ s x, P s x → k ≤ localCount s) :
    k ≤ localCount t := by
  induction r with
  | seed _ h => exact low _ _ h
  | step h rule ok ih =>
    exact ih.trans (le_of_not_gt fun lt =>
      rule.2 ((decrease_iff rule.1 (Sequence.Proofs.valid_close h) ok).mp lt))

theorem necessary (st : store i w t ()) : ¬ twiceWithout i v w t () := by
  intro tr
  have large : 2 ≤ localCount t := by
    apply without_bound tr
    rintro s ⟨⟩ h
    obtain ⟨_, _, ⟨⟩, a, b, eq⟩ := bind_count h
    rw [eq]
    exact Nat.add_le_add (without_bound a fun _ _ st => (store_count st).ge)
      (without_bound b fun _ _ st => (store_count st).ge)
  rw [store_count st] at large
  omega

end SSA.RARelease.Overwrite.Proofs
