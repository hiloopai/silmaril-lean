module

public import Silmaril.Dwarf.Location.Defs
import Silmaril.Proofs.Dwarf.Location.Correspondence

public section

namespace Silmaril.Proofs.Dwarf.Location

open Silmaril.Dwarf.Location

theorem mem_select_iff (ls : Locations) (pc : Nat) (d : Description) :
    d ∈ ls.select pc ↔ ls.Applies pc d := by
  unfold Locations.Applies Locations.select
  dsimp only
  split <;> simp_all [List.isEmpty_iff, List.filter_eq_nil_iff, List.mem_map] <;> grind

private theorem copies_iff (check : Description → Except Fault Bool)
    (ds : List Description) :
    verifyCopies check ds = .ok true ↔ ∀ d ∈ ds, check d = .ok true := by
  induction ds with
  | nil => simp [verifyCopies]
  | cons d ds ih =>
    rw [List.forall_mem_cons, ← ih]
    rw [verifyCopies]
    cases check d <;> cases verifyCopies check ds <;>
      simp [bind, Except.bind, pure, Except.pure]

theorem verifyAtPC_iff (scope : List Span) (ls : Locations) (m : Machine)
    (fb : Option Nat) (e : Expected) :
    verifyAtPC scope ls m fb e = .ok true ↔ AtPCTrue scope ls m fb e := by
  unfold verifyAtPC AtPCTrue
  simp only [← mem_select_iff]
  by_cases ha : m.pc ≥ m.size.modulus
  · simp [ha, Nat.not_lt_of_ge ha]
  have hlt : m.pc < m.size.modulus := by omega
  simp only [ha, hlt, ↓reduceIte, true_and]
  by_cases hs : ∃ s ∈ scope, s.Contains m.pc
  · simp only [List.any_eq_true, decide_eq_true_eq, hs, ↓reduceIte, true_and]
    cases ls.select m.pc <;> simp [copies_iff, verify_iff]
  · simp [List.any_eq_true, hs]

private theorem frame_iff (r : Except Fault Nat) (base : Nat) :
    r.map (· == base) = .ok true ↔ r = .ok base := by
  cases r <;> simp [Except.map]

private theorem guarded_iff (r q : Except Fault Bool) :
    (do if (← r) = false then Except.ok false else q) = .ok true ↔
      r = .ok true ∧ q = .ok true := by
  cases r with
  | error => simp [bind, Except.bind]
  | ok b => cases b <;> simp [bind, Except.bind]

theorem plan_check_iff (p : Plan) (scope : List Span) (m : Machine) (base : Nat)
    (e : Expected) :
    p.check scope m base e = .ok true ↔ p.TrueAt scope m base e := by
  unfold Plan.check Plan.TrueAt
  simp only [← mem_select_iff]
  by_cases h : p.size = m.size
  · cases p.frames.select m.pc <;>
      simp [h, guarded_iff, copies_iff, frame_iff, verifyAtPC_iff, pure, Except.pure]
  · simp [h, bind, Except.bind]

end Silmaril.Proofs.Dwarf.Location
