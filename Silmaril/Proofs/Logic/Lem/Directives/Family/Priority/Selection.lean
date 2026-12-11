module

public import Silmaril.Logic.Lem.Directives.Family.Priority.Check

public section
namespace Silmaril.Logic.Lem.Directives.Family.Priority.Proofs
open Elaboration
open CrossTarget.Scheduled (Site)
variable {ns names ty ps z} (c : Column ns names ty ps) (t : Surface.Target) (hist : List (Site z))

theorem heads_origin {rs : List Request} (h : Heads ns names ps rs) {r} (mem : r ∈ rs) :
    Linker.Address ns .function r.path r.key ∧ (r.path.rest = [] → r.path.root.val ∉ names) ∧
    ∃ s args, (⟨s, .app r.path args⟩ : Surface.Pattern) ∈ ps ∧ args.length = r.arity := by
  induction h with
  | nil => cases mem
  | wild _ ih =>
    obtain ⟨addr, free, s, args, atRow, len⟩ := ih mem
    exact ⟨addr, free, s, args, .tail _ atRow, len⟩
  | app free addr _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨addr, free, _, _, .head _, rfl⟩
    obtain ⟨addr, free, s, args, atRow, len⟩ := ih tail
    exact ⟨addr, free, s, args, .tail _ atRow, len⟩

private theorem skipped (s : Status) : (!s.stops) = true ↔ s = .other ∨ s = .incomplete := by
  cases s <;> decide

theorem latest_iff (a : Site z) :
    latest c t hist = some a ↔
    (status c t a = .eligible ∨ status c t a = .unresolved) ∧
      ∃ newer older, hist.reverse = newer ++ a :: older ∧
        ∀ b ∈ newer, status c t b = .other ∨ status c t b = .incomplete := by
  rw [latest, List.find?_eq_some_iff_append]
  simp only [skipped]
  simp only [Status.stops, decide_eq_true_eq]

theorem default_iff : choose c t hist = .ok none ↔ ∀ a ∈ hist, status c t a = .other := by
  have no : permitsDefault c t hist ↔ ∀ a ∈ hist, status c t a = .other := by
    simp [permitsDefault, List.all_eq_true]
  unfold choose
  split
  · simp [reject, no]
  next a eq =>
    have mem : a ∈ hist := List.mem_reverse.mp (List.mem_of_find?_eq_some eq)
    have stop := (latest_iff c t hist a).mp eq |>.1
    have bad : ¬ ∀ b ∈ hist, status c t b = .other := by
      intro ok
      simp [ok a mem] at stop
    simp only [bad, iff_false]
    split
    · split
      · simp
      · split <;> simp [reject]
    · simp [reject]

theorem recognized_iff : recognized c t hist ↔ Recognized c t hist := by
  have matchesKey (a : Site z) (r : Request) :
      r.signature ∈ registered c t a ↔
        ∃ q, checkSite t a = .ok q ∧ q.key = c.key ∧ r.signature ∈ signatures t q := by
    unfold registered
    cases checkSite t a with
    | error _ => simp
    | ok q => by_cases h : q.key = c.key <;> simp [h]
  simp only [recognized, Recognized, List.all_eq_true, decide_eq_true_eq, List.mem_flatMap, matchesKey]

theorem winner_iff : (∃ a, choose c t hist = .ok (some a)) ↔ Nonempty (Winner c t hist) := by
  constructor
  · rintro ⟨a, _⟩
    exact ⟨a⟩
  · rintro ⟨a⟩
    unfold choose
    split
    next h => simp [a.first] at h
    next b h =>
      cases Option.some.inj (h.symm.trans a.first)
      simp only [a.eligible, ↓reduceDIte]
      split
      next _ e => simp [a.exactCheck] at e
      next q e =>
        cases Except.ok.inj (e.symm.trans a.exactCheck)
        rw [dite_eq_left ⟨a.subject, a.members⟩]
        exact ⟨_, rfl⟩

end Silmaril.Logic.Lem.Directives.Family.Priority.Proofs
