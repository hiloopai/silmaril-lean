module

public import Silmaril.Proofs.SSA.RARelease.Overwrite.Count
import Silmaril.Proofs.SSA.RARelease.Sequence.Law

/-! Local message counts add under concrete bind, even with interruptions. -/

@[expose] public section

namespace SSA.RARelease.Overwrite.Proofs

open RADKL Traces Sequence
variable {n : ℕ} {V X Y : Type} {t : Trace n V} {i : Fin n} {v w : V}
  {P : Traces.Beh n V X} {K : X → Traces.Beh n V Y} {x : X} {y : Y}

theorem extract (tr : Traces.Close Rule P t x) :
    ∃ s, s.Valid ∧ P s x ∧ localCount s = localCount t := by
  induction tr with
  | seed v h => exact ⟨_, v, h, rfl⟩
  | step h rule _ ih =>
    obtain ⟨s, v, hit, eq⟩ := ih
    exact ⟨s, v, hit, eq.trans (rule_count rule (Sequence.Proofs.valid_close h))⟩

theorem bind_count (tr : Traces.bind P K t y) :
    ∃ s u x, P s x ∧ K x u y ∧ localCount t = localCount s + localCount u := by
  obtain ⟨_, _, ⟨s, u, x, h, k, _, rfl⟩, eq⟩ := extract tr
  exact ⟨s, u, x, h, k, by simpa [localCount] using eq.symm⟩

theorem store_count (st : store i v t ()) : localCount t = 1 := by
  classical
  obtain ⟨_, _, ⟨μ, m, steps, new, _⟩, eq⟩ := extract st
  rw [← eq]
  simp [localCount, steps, Finset.card_insert_of_notMem new]

theorem disjoint (st : store i w t ()) : ¬ Traces.bind (store i v) (fun _ => store i w) t () := by
  intro tr
  obtain ⟨_, _, ⟨⟩, first, second, eq⟩ := bind_count tr
  rw [store_count st, store_count first, store_count second] at eq
  cases eq

theorem reads_count {p : Code n V X} (tr : reads p t x) : localCount t = 0 := by
  obtain ⟨_, xs, _, rfl, _⟩ := tr
  simp [localCount, diagonal, Function.comp_def]

theorem releases_count {ws : List (Fin n × V)} {r : X} (tr : releases r ws t x) :
    localCount t = ws.length := by
  induction ws generalizing t with
  | nil => exact reads_count tr
  | cons p ws ih =>
    obtain ⟨_, _, ⟨⟩, first, rest, eq⟩ := bind_count tr
    rw [eq, store_count first, ih rest, List.length_cons, Nat.add_comm]

end SSA.RARelease.Overwrite.Proofs
