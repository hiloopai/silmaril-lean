module

public import Silmaril.SSA.AssertionPowerset.Heap.Defs

public section

namespace Silmaril.SSA.AssertionPowerset.Heap.Proofs

open Silmaril.Relational.UB

variable {L V : Type} {a b c d e : Heap L V}

theorem ext (h : ∀ i, a.get i = b.get i) : a = b := by
  cases a; cases b
  cases funext h
  rfl

theorem union_comm (h : Union a b c) : Union b a c := fun i => (h i).symm

theorem union_assoc (h : Union a b d) (k : Union d c e) :
    ∃ bc, Union b c bc ∧ Union a bc e := by
  refine ⟨merge b c, ?_, ?_⟩ <;> intro i
  all_goals
    have := h i
    have := k i
    cases eq : b.get i <;> simp [merge, eq] <;> grind

theorem union_func (h : Union a b c) (k : Union a b d) : c = d := by
  apply ext
  intro i
  have := h i
  have := k i
  grind

theorem union_cancel (h : Union a b c) (k : Union d b c) : a = d := by
  apply ext
  intro i
  have := h i
  have := k i
  grind

theorem disjoint_iff : (∃ w, Union a b w) ↔ ∀ i, a.get i = none ∨ b.get i = none := by
  refine ⟨fun ⟨w, h⟩ i => (h i).imp And.left And.left, fun h => ⟨merge a b, ?_⟩⟩
  intro i
  have := h i
  cases eq : a.get i <;> simp [merge, eq]
  grind

theorem fresh [Infinite L] (a : Heap L V) : ∃ i, a.get i = none := by
  obtain ⟨i, hi⟩ := a.finite.exists_notMem
  exact ⟨i, not_not.mp hi⟩

variable [DecidableEq L]

theorem get_put (a : Heap L V) (i : L) (v : Option V) : (a.put i v).get i = v :=
  Function.update_self ..

theorem put_put (a : Heap L V) (i : L) (v w : Option V) :
    (a.put i v).put i w = a.put i w := by
  apply ext
  intro l
  simp [put]

theorem put_get (a : Heap L V) (i : L) : a.put i (a.get i) = a := by
  apply ext
  intro l
  simp [put]

theorem union_put (h : Union a b c) {i : L} (hi : b.get i = none) (v : Option V) :
    Union (a.put i v) b (c.put i v) := by
  intro l
  by_cases eq : l = i
  · subst l; exact Or.inr ⟨hi, (get_put ..).trans (get_put ..).symm⟩
  · simpa [put, Function.update_of_ne eq] using h l

theorem wp_alloc (v : V) (a : Heap L V) (Q : L × Heap L V → Prop) :
    Catastrophic.wp Q (alloc v a) ↔ ∀ i, a.get i = none → Q (i, a.put i (some v)) := by
  constructor
  · exact fun h i hi => h _ ⟨hi, rfl⟩
  · rintro h ⟨i, w⟩ ⟨hi, hw⟩
    change w = a.put i (some v) at hw
    subst w
    exact h i hi

variable {X : Type}

omit [DecidableEq L] in
theorem read_known {i : L} {v : V} (h : a.get i = some v) (k : V → Beh (Heap L V) X) :
    seq (read i) k a = k v a := by
  simp [seq, read, h]

theorem write_same {i : L} {v : V} (h : a.get i = some v) (c : Beh (Heap L V) X) :
    seq (write i v) (fun _ => c) a = c a := by
  have e : a.put i (some v) = a := by rw [← h, put_get]
  simp [seq, write, h, e]

theorem write_write (i : L) (v w : V) :
    seq (write i v) (fun _ => write i w) = write i w := by
  funext a
  cases e : a.get i <;> simp [seq, write, e, get_put, put_put]

theorem write_free (i : L) (v : V) :
    seq (write i v) (fun _ => free i) = free i := by
  funext a
  cases e : a.get i <;> simp [seq, write, free, e, get_put, put_put]

theorem alloc_write (v w : V) (k : L → Beh (Heap L V) X) :
    seq (alloc v) (fun i => seq (write i w) (fun _ => k i)) = seq (alloc w) k := by
  funext a
  apply wp_ext
  intro Q
  simp only [seq, Catastrophic.wp_bind, wp_alloc, write, get_put, Catastrophic.wp_pure, put_put]

theorem alloc_free [Infinite L] (v : V) :
    seq (alloc v) free = (ret () : Beh (Heap L V) Unit) := by
  funext a
  apply wp_ext
  intro Q
  simp only [seq, ret, Catastrophic.wp_bind, wp_alloc, free, get_put, Catastrophic.wp_pure, put_put]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := fresh a
    simpa only [← hi, put_get] using h i hi
  · intro h i hi
    rwa [← hi, put_get]

end Silmaril.SSA.AssertionPowerset.Heap.Proofs
