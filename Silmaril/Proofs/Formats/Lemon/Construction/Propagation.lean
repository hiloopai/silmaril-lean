module
public import Silmaril.Formats.Lemon.Table.Construction.Propagation.Defs

namespace Silmaril.Proofs.Formats.Lemon.Construction.Propagation

open Silmaril.Formats.Lemon.Table.Construction.Propagation

private theorem subset_sound {a b bit : Nat} (checked : subset a b = true)
    (set : a.testBit bit = true) : b.testBit bit = true := by
  have h := congrArg (Nat.testBit · bit) (beq_iff_eq.mp checked)
  simpa [Nat.testBit_and, set] using h

private theorem union_bit {groups : List Group} {bit : Nat}
    (set : (union groups).testBit bit = true) : ∃ group ∈ groups, group.bits.testBit bit = true := by
  induction groups with
  | nil => simp [union] at set
  | cons group rest ih =>
    simp only [union, Nat.testBit_or, Bool.or_eq_true] at set
    rcases set with here | later
    · exact ⟨group, List.mem_cons_self, here⟩
    · obtain ⟨prior, mem, hbit⟩ := ih later
      exact ⟨prior, List.mem_cons_of_mem _ mem, hbit⟩

private theorem checked_node {w : Witness} (checked : checkRows w 0 w.rowCount = true)
    {a : Address} {node : Node} (found : w.nodeAt a = some node) : checkNode w a node = true := by
  obtain ⟨state, item⟩ := a
  by_cases bound : state < w.rowCount
  · have rowTest := List.all_eq_true.mp checked state
      (List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa⟩)
    cases h : w.rowAt state with
    | none => simp [Witness.nodeAt, h] at found
    | some row =>
      simp only [Witness.nodeAt, h, Option.bind_some] at found
      simp only [h, Option.any_some] at rowTest
      have test := List.all_eq_true.mp rowTest item
        (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1)
      simpa [found] using test
  · simp [Witness.nodeAt, Witness.rowAt, bound] at found

private theorem group_sound {w : Witness} (checked : checkRows w 0 w.rowCount = true)
    {a : Address} {node : Node} {group : Group} {bit : Nat}
    (found : w.nodeAt a = some node) (mem : group ∈ node.groups)
    (set : group.bits.testBit bit = true) : Derives w a bit := by
  generalize rank : group.rank = n
  induction n using Nat.strongRecOn generalizing a node group with
  | ind n ih =>
    have test := checked_node checked found
    simp only [checkNode, Bool.and_eq_true] at test
    have groupTest := List.all_eq_true.mp test.2 group (by simpa using mem)
    cases origin : group.origin with
    | none => exact .seed found (subset_sound (by simpa [checkGroup, origin] using groupTest) set)
    | some reason =>
      obtain ⟨source, index⟩ := reason
      cases fromAt : w.nodeAt source with
      | none => simp [checkGroup, origin, fromAt] at groupTest
      | some parent =>
        cases parentAt : parent.groups[index]? with
        | none => simp [checkGroup, origin, fromAt, parentAt] at groupTest
        | some earlier =>
          simp only [checkGroup, origin, fromAt, Option.any_some, parentAt, Bool.and_eq_true,
            List.any_eq_true, decide_eq_true_eq] at groupTest
          obtain ⟨⟨_, edge, rfl⟩, lower, subset⟩ := groupTest
          have present := Array.mem_iff_getElem?.mpr ⟨index, parentAt⟩
          exact .step fromAt edge (ih earlier.rank (rank ▸ lower) fromAt present
            (subset_sound subset set) rfl)

public theorem exact_of_checks {w : Witness} (checked : checkRows w 0 w.rowCount = true)
    (a : Address) (bit : Nat) : w.contains a bit = true ↔ Derives w a bit := by
  constructor
  · intro set
    cases found : w.nodeAt a with
    | none => simp [Witness.contains, found] at set
    | some node =>
      have test := checked_node checked found
      simp only [checkNode, Bool.and_eq_true, beq_iff_eq] at test
      have hit : (union node.groups.toList).testBit bit = true := by
        simpa [Witness.contains, found, ← test.1.2] using set
      obtain ⟨group, mem, proof⟩ := union_bit hit
      exact group_sound checked found (by simpa using mem) proof
  · intro derives
    induction derives with
    | seed found set =>
      have test := checked_node checked found
      simp only [checkNode, Bool.and_eq_true] at test
      have proof := subset_sound test.1.1.1 set
      simpa [Witness.contains, found] using proof
    | @step source target parent bit found edge _ ih =>
      have test := checked_node checked found
      simp only [checkNode, Bool.and_eq_true] at test
      have covers := List.all_eq_true.mp test.1.1.2 _ edge
      cases targetAt : w.nodeAt target with
      | none => simp [targetAt] at covers
      | some node =>
        have set : parent.bits.testBit bit = true := by simpa [Witness.contains, found] using ih
        have proof := subset_sound (by simpa [targetAt] using covers) set
        simpa [Witness.contains, targetAt] using proof

public theorem checkRows_append {w : Witness} {start left right : Nat}
    (first : checkRows w start left = true)
    (last : checkRows w (start + left) right = true) :
    checkRows w start (left + right) = true := by
  unfold checkRows at *
  rw [← List.range'_append_1, List.all_append, first, last]
  rfl

end Silmaril.Proofs.Formats.Lemon.Construction.Propagation
