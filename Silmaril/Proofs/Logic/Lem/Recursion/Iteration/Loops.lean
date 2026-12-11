module

public import Silmaril.Logic.Lem.Recursion.Iteration.Defs
import Silmaril.Semantics.Domain.Parameterized.Indexed.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.Iteration.Loop.Proofs
variable {α : Type} (L : Loop α) {x y z : α}

theorem unique (p : L.Trace x y) (q : L.Trace x z) : y = z := by
  induction p with
  | done h => cases q <;> simp_all
  | more h p ih => cases q <;> simp_all

theorem trace_iff : L.Trace x y ↔ ∃ n, L.bounded n x = y ∧ L.stop y = true := by
  constructor
  · intro h
    induction h with
    | done h => exact ⟨0, rfl, h⟩
    | more h _ ih =>
      obtain ⟨n, e, ok⟩ := ih
      exact ⟨n+1, by simp [bounded, h, e], ok⟩
  · rintro ⟨n, hn, hs⟩
    induction n generalizing x with
    | zero => cases hn; exact .done hs
    | succ n ih =>
      cases h : L.stop x
      · exact .more h (ih (by simpa [bounded, h] using hn))
      · simp [bounded, h] at hn; cases hn; exact .done hs

theorem domain_iff : L.Domain x ↔ Acc L.Follows x := by
  constructor
  · rintro ⟨y, h⟩
    induction h with
    | done h => exact .intro _ fun z hz => by simp [Follows, h] at hz
    | more h _ ih => exact .intro _ fun z hz => hz.2 ▸ ih
  · intro h
    induction h with
    | intro x _ ih =>
      cases hx : L.stop x
      · obtain ⟨y, t⟩ := ih _ ⟨hx, rfl⟩
        exact ⟨y, .more hx t⟩
      · exact ⟨x, .done hx⟩

theorem mem_graph : y ∈ L.graph x ↔ L.Trace x y := by
  rw [graph, Semantics.Domain.Parameterized.mem_lfp_iff_forall_closed]
  constructor
  · intro h
    apply h (fun i => {j | L.Trace i j})
    intro i j hj
    change j ∈ (if L.stop i then {i} else {k | L.Trace (L.next i) k}) at hj
    cases hi : L.stop i
    · exact .more hi (by simpa [hi] using hj)
    · simp [hi] at hj; cases hj; exact .done hi
  · intro h m closed
    induction h with
    | done h => apply closed; simp [graphStep, h]
    | more h _ ih => apply closed; simpa [graphStep, h] using ih

theorem guarded_iff (g : α → α) : (∀ x, L.Domain x → L.Step g x) ↔ L.Completes g := by
  constructor
  · intro h x y t
    induction t with
    | done k => simpa [Step, k] using h _ ⟨_, .done k⟩
    | more k t ih => simpa [Step, k, ih] using h _ ⟨_, .more k t⟩
  · rintro h x ⟨y, t⟩
    rw [Step, h _ _ t]
    cases t with
    | done k => simp [k]
    | more k t => simp [k, h _ _ t]

theorem solves_iff (g : α → α) :
    L.Solves g ↔ L.Completes g ∧ ∀ x, ¬L.Domain x → g x = g (L.next x) := by
  have failed (x : α) (h : ¬ L.Domain x) : L.stop x ≠ true := fun k => h ⟨x, .done k⟩
  constructor
  · intro ok
    exact ⟨(guarded_iff L g).mp (fun x _ => ok x), fun x h => by simpa [Step, failed x h] using ok x⟩
  · rintro ⟨ok, same⟩ x
    by_cases h : L.Domain x
    · exact (guarded_iff L g).mpr ok x h
    · simpa [Step, failed x h] using same x h

theorem completes (q : ForallNat) (outside : α → α) : L.Completes (L.complete q outside) := by
  intro x y t
  unfold complete
  split
  next h =>
    obtain ⟨n, hn, hs⟩ := (trace_iff L).mp t
    have miss := (q.sound _).mp h n
    simp [hit, hn, hs] at miss
  next h =>
    exact unique L ((trace_iff L).mpr ⟨_, rfl, Nat.find_spec (L.hasHit q x h)⟩) t

theorem complete_outside (q : ForallNat) (outside : α → α) (hx : ¬L.Domain x) :
    L.complete q outside x = outside x := by
  unfold complete
  split
  · rfl
  · rename_i h
    obtain ⟨n, hn⟩ := L.hasHit q x h
    exact (hx ⟨_, (trace_iff L).mpr ⟨n, rfl, hn⟩⟩).elim

theorem uniform (q : ForallNat) (v : α) : L.Solves (L.complete q (fun _ => v)) := by
  refine (solves_iff L _).mpr ⟨completes L q _, fun x h => ?_⟩
  have k : L.stop x = false := Bool.eq_false_iff.mpr fun k => h ⟨_, .done k⟩
  have h' : ¬ L.Domain (L.next x) := fun ⟨y, t⟩ => h ⟨y, .more k t⟩
  rw [complete_outside L _ _ h, complete_outside L _ _ h']

theorem total_iff (q : ForallNat) (v : α) (wf : WellFounded L.Follows) (g : α → α) :
    L.Solves g ↔ g = L.complete q (fun _ => v) := by
  refine ⟨fun e => funext fun x => ?_, fun e => e.symm ▸ uniform L q v⟩
  obtain ⟨y, t⟩ := (domain_iff L).mpr (wf.apply x)
  exact (((solves_iff L g).mp e).1 _ _ t).trans (completes L q _ x y t).symm

end Silmaril.Logic.Lem.Recursion.Iteration.Loop.Proofs
