module

public import Silmaril.Dwarf.Types.Entries.Closure.Reach

public section
namespace Silmaril.Proofs.Dwarf.Types.Entries.Closure

open Silmaril.Dwarf Silmaril.Dwarf.Types.Entries.Closure
open Info (Catalog Target)
variable {cat : Catalog} {ds out : List Target} {rank : Target → Nat}

theorem order {n : Nat} (ok : schedule cat n ds = some out) :
    ds.Perm out ∧ out.Pairwise (fun d x => x ∉ needs cat d) ∧
      ∀ d ∈ out, d ∉ needs cat d := by
  induction n generalizing ds out with
  | zero => cases ds <;> simp [schedule] at ok; simp [ok]
  | succ n ih =>
    by_cases h : ds = []
    · simp [schedule, h] at ok; simp [h, ok]
    simp [schedule, h, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨d, hd, tail, ht, rfl⟩ := ok
    have hm := List.mem_of_find?_eq_some hd
    have ready : ∀ y ∈ needs cat d, y ∉ ds := by simpa using List.find?_some hd
    obtain ⟨hp, ho, hs⟩ := ih ht
    have perm := (List.perm_cons_erase hm).trans (hp.cons d)
    refine ⟨perm, List.pairwise_cons.mpr ⟨?_, ho⟩, ?_⟩
    · intro y hy hy'
      exact ready y hy' (perm.mem_iff.mpr (by simp [hy]))
    · simp only [List.forall_mem_cons]
      exact ⟨fun e => ready d e hm, hs⟩

theorem minimum (rank : Target → Nat) (ds : List Target) (h : ds ≠ []) :
    ∃ x ∈ ds, ∀ y ∈ ds, rank x ≤ rank y := by
  induction ds with
  | nil => contradiction
  | cons d ds ih =>
    by_cases e : ds = []
    · exact ⟨d, by simp, by simp [e]⟩
    obtain ⟨x, hx, hm⟩ := ih e
    by_cases le : rank d ≤ rank x
    · exact ⟨d, by simp, by simpa using (fun y hy => Nat.le_trans le (hm y hy))⟩
    · exact ⟨x, by simp [hx], by simpa [Nat.le_of_not_ge le] using hm⟩

theorem complete (n : Nat) (bound : ds.length ≤ n) (ranked : Ranked cat ds rank) :
    ∃ out, schedule cat n ds = some out := by
  induction n generalizing ds with
  | zero =>
    have h : ds = [] := List.length_eq_zero_iff.mp (by omega)
    simp [schedule, h]
  | succ n ih =>
    by_cases h : ds = []
    · simp [schedule, h]
    cases he : ds.find? (fun x => decide (∀ y ∈ needs cat x, y ∉ ds)) with
    | none =>
      obtain ⟨x, hx, hm⟩ := minimum rank ds h
      exfalso
      apply List.find?_eq_none.mp he x hx
      apply decide_eq_true
      intro y hy hmem
      exact Nat.not_lt_of_ge (hm y hmem) (ranked x hx y hy)
    | some d =>
      have hb : (ds.erase d).length ≤ n := by
        rw [List.length_erase_of_mem (List.mem_of_find?_eq_some he)]; omega
      obtain ⟨out, ho⟩ := ih hb (fun x hx => ranked x (List.mem_of_mem_erase hx))
      exact ⟨d :: out, by simp [schedule, h, he, ho]⟩

end Silmaril.Proofs.Dwarf.Types.Entries.Closure
