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

private theorem copies_iff (m : Machine) (fb : Option Nat) (e : Expected)
    (ds : List Description) :
    verifyCopies m fb e ds = .ok true ↔ ∀ d ∈ ds, LocalTrue d m fb e := by
  induction ds with
  | nil => simp [verifyCopies]
  | cons d ds ih =>
    rw [List.forall_mem_cons, ← verify_iff, ← ih]
    rw [verifyCopies]
    cases verify d m fb e <;> cases verifyCopies m fb e ds <;>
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
    cases ls.select m.pc <;> simp [copies_iff]
  · simp [List.any_eq_true, hs]

end Silmaril.Proofs.Dwarf.Location
