module

public import Silmaril.Machine.BPF.Model.Defs

public section

namespace Silmaril.Proofs.Machine.BPF.Model

open Silmaril.Machine.BPF.Model

variable {P S E R F W Q A T : Type}

/-- If no finite run exists, progress supplies a successor with no finite run. -/
theorem exists_run {m : System S E R F} (h : m.Progress) (s : S) : ∃ r, m.Runs s r := by
  classical
  let stops := fun x => ∃ es r, m.Runs x (.finite es r)
  by_cases hs : stops s
  · obtain ⟨es, r, hr⟩ := hs
    exact ⟨.finite es r, hr⟩
  · let Live := {x : S // ¬ stops x}
    have advance : ∀ x : Live, ∃ y : E × Live, m.step x.val y.1 y.2.val := by
      intro x
      rcases h x.val with ⟨r, hf⟩ | ⟨e, t, he⟩
      · exact (x.property ⟨[], r, x.val, .nil _, hf⟩).elim
      · have ht : ¬ stops t := by
          rintro ⟨es, r, u, hp, hf⟩
          exact x.property ⟨e :: es, r, u, .cons he hp, hf⟩
        exact ⟨(e, ⟨t, ht⟩), he⟩
    let next := fun x => Classical.choose (advance x)
    let path : Nat → Live := Nat.rec ⟨s, hs⟩ (fun _ x => (next x).2)
    exact ⟨.diverges (fun n => (next (path n)).1), fun n => (path n).val, rfl,
      fun n => Classical.choose_spec (advance (path n))⟩

variable (vm : VM P S Q A R F) {env : Env W Q A}

theorem single_progress (h : env.Total) (p : P) : (vm.single env p).Progress := by
  intro x
  cases hn : vm.next p x.1 with
  | stop o => exact .inl ⟨_, o, hn, rfl⟩
  | internal s => exact .inr ⟨none, (s, x.2), by simp [VM.single, hn]⟩
  | request q k =>
    obtain ⟨a, w, hw⟩ := h x.2 q
    refine .inr ⟨some (q, a), (k a, w), ?_⟩
    simp only [VM.single, hn]
    exact ⟨a, hw, rfl, rfl⟩

theorem concurrent_progress (h : env.Total) (ps : T → P) :
    (vm.concurrent env ps).Progress := by
  classical
  intro x
  let done := fun j => ∃ v, vm.next (ps j) (x.1 j) = .stop (.returned v)
  by_cases hall : ∀ j, done j
  · exact .inl ⟨.returned (fun j => Classical.choose (hall j), x.2),
      rfl, fun j => Classical.choose_spec (hall j)⟩
  · obtain ⟨j, hj⟩ := Classical.not_forall.mp hall
    rcases single_progress vm h (ps j) (x.1 j, x.2) with ⟨_, o, ho, _⟩ | ⟨e, y, he⟩
    · cases o with
      | returned v => exact (hj ⟨v, ho⟩).elim
      | faulted f => exact .inl ⟨.faulted (j, f), ho⟩
      | ub => exact .inl ⟨.ub, j, ho⟩
    · refine .inr ⟨(j, e), (fun k => if k = j then y.1 else x.1 k, y.2), ?_, ?_⟩
      · simpa using he
      · intro k hk
        simp [hk]

end Silmaril.Proofs.Machine.BPF.Model
