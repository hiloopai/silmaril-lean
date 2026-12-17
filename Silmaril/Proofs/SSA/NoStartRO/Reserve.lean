module

public import Silmaril.SSA.NoStartRO.Defs

/-! How the reserved parts change in a total step. Independent proofs
for Neel Krishnaswami's SC model. -/

public section

universe u
namespace SSA.NoStartRO.Proofs

open Nom SepAlg
open scoped ProdAlg

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {sem : F → Set (Part A W F)} {p b x : Part A W F} {a : A} {R : F}

theorem reserved_cell (h : Deposit sem a R emp) :
    Reserved sem (cell W a (LCell.full false R)) := by
  refine ⟨{a}, fun _ => emp, emp, emp, _, BigJoin.singleton _ a, Sub.of_join_left (join_emp _),
    join_emp _, noHeld_cell_iff.mpr rfl, ?_⟩
  intro i B key
  change (FMap.single a (LCell.full false R)).val i = _ at key
  by_cases e : i = a
  · subst i
    rw [FMap.val_single_self] at key
    obtain rfl : R = B := congrArg LCell.fml (Option.some.inj key)
    exact ⟨Finset.mem_singleton_self _, h⟩
  · rw [FMap.val_single_of_ne e] at key
    cases key

theorem reserved_sub (h : Reserved sem p) (j : Join b x p) : Reserved sem b := by
  obtain ⟨s, d, r, g, z, prod, sub, fit, free, keys⟩ := h
  obtain ⟨g', add, fit'⟩ := join_assoc j fit
  exact ⟨s, d, r, g', z, prod, sub.trans (Sub.of_join_right add), fit', free, keys⟩

/-- Allocate a fresh handle outside the entire frame, not just the parent. -/
theorem reserved_handle (h : Reserved sem p) (D : Finset A) (B : F) :
    ∃ a ∉ D, ∃ p', Join p (hdl W a B) p' ∧ Reserved sem p' := by
  obtain ⟨s, d, r, g, z, prod, sub, fit, free, keys⟩ := h
  obtain ⟨a, fresh⟩ := Infinite.exists_notMem_finset (D ∪ z.2.1.dom)
  have add := join_hdl_of_not_mem B (fun e => fresh (Finset.mem_union_right _ e))
  obtain ⟨p', j, fit'⟩ := join_assoc (join_comm fit) add
  exact ⟨a, fun e => fresh (Finset.mem_union_left _ e), p', j,
    s, d, r, g, _, prod, sub, join_comm fit', free, keys⟩

/-- Transfer the new invariant from the parent to the deposits. -/
theorem reserved_new (h : Reserved sem p) (D : Finset A) (j : Join b x p) (mem : x ∈ sem R) :
    ∃ a ∉ D, ∃ p', Join b (cell W a (LCell.full false R)) p' ∧ Reserved sem p' := by
  obtain ⟨s, d, r, g, z, prod, ⟨u, rest⟩, fit, free, keys⟩ := h
  obtain ⟨g', put, fit'⟩ := join_assoc j fit
  obtain ⟨r', deposit, remain⟩ := join_assoc' put (join_comm rest)
  obtain ⟨a, fresh⟩ := Infinite.exists_notMem_finset (D ∪ s ∪ z.2.2.1.dom)
  simp only [Finset.mem_union, not_or] at fresh
  have add := join_cell_of_not_mem (LCell.full false R) fresh.2
  obtain ⟨p', parent, whole⟩ := join_assoc (join_comm fit') add
  refine ⟨a, fresh.1.1, p', parent, insert a s, Function.update d a x, r', g', _,
    BigJoin.put fresh.1.2 prod deposit, Sub.of_join_left remain, join_comm whole,
    free.join add (noHeld_cell_iff.mpr rfl), ?_⟩
  intro i B key
  by_cases e : i = a
  · subst i
    rw [cell_full_sub (Sub.of_join_right add)] at key
    obtain rfl : R = B := congrArg LCell.fml (Option.some.inj key)
    rw [Function.update_self]
    exact ⟨Finset.mem_insert_self .., .inl mem⟩
  · rw [join_cell_val_of_ne add e] at key
    obtain ⟨hi, valid⟩ := keys i B key
    rw [Function.update_of_ne e]
    exact ⟨Finset.mem_insert_of_mem hi, valid⟩

/-- After removing a whole cell, its name is available again. -/
theorem vacant (j : Join b (cell W a (LCell.full false R)) p) : a ∉ b.2.2.1.dom := by
  have eq := join_cancel j (join_cell_erase (cell_full_sub (Sub.of_join_right j)))
  rw [eq]
  exact FMap.not_mem_dom_iff.mpr (FMap.val_erase_self ..)

/-- Choose a compatible outcome of destruction. In the exchange case
the new cell at the old name has the very same deposit. -/
theorem reserved_destroy (h : Reserved sem p) (j : Join b (cell W a (LCell.full false R)) p) :
    ∃ x ∈ sem R, ∃ p', Join b x p' ∧ Reserved sem p' := by
  obtain ⟨s, d, r, g, z, prod, sub, fit, free, keys⟩ := h
  obtain ⟨y, base, take⟩ := join_assoc (join_comm j) fit
  have old := join_comm take
  have avail := vacant old
  have free' := NoHeld.of_heldLe (HeldLe.of_join_left old) free
  obtain ⟨ha, dep⟩ := keys a R (cell_full_sub (Sub.of_join_right old))
  rcases dep with mem | ⟨B, mem, deposited⟩
  · obtain ⟨r', prod', part⟩ := prod.take ha
    obtain ⟨u, rest⟩ := sub
    obtain ⟨g', rem, pull⟩ := join_assoc part (join_comm rest)
    obtain ⟨p', j', fit'⟩ := join_assoc' base pull
    refine ⟨d a, mem, p', j', s.erase a, d, r', g', y, prod', Sub.of_join_left rem, fit', free', ?_⟩
    intro i C key
    have ne : i ≠ a := fun e => avail (e ▸ FMap.mem_dom_of_eq_some key)
    obtain ⟨hi, ok⟩ := keys i C ((join_cell_val_of_ne old ne).trans key)
    exact ⟨Finset.mem_erase.mpr ⟨ne, hi⟩, ok⟩
  · have add := join_cell_of_not_mem (LCell.full false B) avail
    obtain ⟨p', add', fit'⟩ := join_assoc (join_comm base) add
    refine ⟨_, mem, p', add', s, d, r, g, _, prod, sub, join_comm fit',
      free'.join add (noHeld_cell_iff.mpr rfl), ?_⟩
    intro i C key
    by_cases e : i = a
    · subst i
      rw [cell_full_sub (Sub.of_join_right add)] at key
      obtain rfl : B = C := congrArg LCell.fml (Option.some.inj key)
      exact ⟨ha, .inl deposited⟩
    · rw [join_cell_val_of_ne add e] at key
      exact keys i C ((join_cell_val_of_ne old e).trans key)

end SSA.NoStartRO.Proofs
