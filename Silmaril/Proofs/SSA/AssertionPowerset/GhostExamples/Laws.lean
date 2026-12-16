module

public import Silmaril.SSA.AssertionPowerset.GhostExamples.Defs

public section

namespace Silmaril.SSA.AssertionPowerset.Ghost.Proofs

open SSA.SepAlg Silmaril.Relational.UB

private theorem on_bit (f : Bool → Bool) (b : Bool) (g : Heap Nat Bool) :
    reset f (g.put 0 (some b)) = Catastrophic.pure (f b, g.put 0 (some false)) := by
  simp [reset, seq, Heap.read, Heap.write, Heap.get_put, Heap.put_put, ret]

theorem reset_valid (f : Bool → Bool) : Triple bits (reset f) (fun _ => {Heap.cell 0 false}) := by
  rintro _ ⟨b, rfl⟩ g w j
  obtain ⟨h, rfl⟩ := Heap.union_cell.mp j
  rw [on_bit, Catastrophic.wp_pure]
  exact ⟨_, rfl, Heap.union_cell.mpr ⟨h, rfl⟩⟩

private theorem after (f : Bool → Bool) (g : Heap Nat Bool) (Q : Bool × Heap Nat Bool → Prop) :
    Catastrophic.wp Q (seq (inhale bits) (fun _ => reset f) g) ↔
      (g.get 0 = none → ∀ b, Q (f b, g.put 0 (some false))) := by
  rw [seq, Catastrophic.wp_bind, inhale, Catastrophic.wp_defined]
  constructor
  · intro h e b
    have q := h (PUnit.unit, g.put 0 (some b)) ⟨_, ⟨b, rfl⟩, Heap.union_cell.mpr ⟨e, rfl⟩⟩
    simpa [on_bit] using q
  · rintro q ⟨x, w⟩ ⟨_, ⟨b, rfl⟩, j⟩
    have hw : w = g.put 0 (some b) := (Heap.union_cell.mp j).2
    simpa [hw, on_bit] using q (Heap.union_cell.mp j).1 b

theorem inhale_loses_identity :
    Equal {emp} (seq (inhale bits) (fun _ => reset id)) (seq (inhale bits) (fun _ => reset Bool.not))
        (fun _ => {Heap.cell 0 false}) ∧
      ∀ h ∈ bits, reset id h ≠ reset Bool.not h := by
  constructor
  · refine ⟨triple_seq (inhale_valid bits) (fun _ => reset_valid id),
      triple_seq (inhale_valid bits) (fun _ => reset_valid Bool.not), ?_⟩
    intro a ha g w j
    apply wp_ext
    intro Q
    rw [after, after]
    exact ⟨fun h e b => h e (!b), fun h e b => by simpa using h e (!b)⟩
  · rintro _ ⟨b, rfl⟩ e
    unfold Heap.cell at e
    rw [on_bit, on_bit] at e
    have q := congrArg (Catastrophic.wp (fun p => p.1 = b)) e
    cases b <;> simp at q

theorem assume_write_dependent :
    ¬ Commutes (star {emp} bits) (assumePart {Heap.cell 0 true}) (Heap.write 0 true) := by
  intro comm
  let h : Heap Nat Bool := Heap.cell 0 false
  have hp : h ∈ star {emp} bits := ⟨emp, h, rfl, ⟨false, rfl⟩, join_comm (join_emp h)⟩
  have e := comm Unit (fun _ _ => ret ()) h hp emp h (join_emp h)
  have q := congrArg (Catastrophic.wp (fun _ => False)) e
  simp [seq, assumePart, guard, contents, show h.get 0 = some false from Heap.get_put ..,
    Heap.get_put, Heap.write, ret] at q

end Silmaril.SSA.AssertionPowerset.Ghost.Proofs
