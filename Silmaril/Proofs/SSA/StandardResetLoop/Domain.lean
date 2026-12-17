module

public import Silmaril.SSA.StandardResetLoop.Defs

/-! The fourth edge conflicts with every ordinary edge and with the held vertex. -/

@[expose] public noncomputable section

namespace SSA.StandardResetLoop.Proofs

open StandardReset Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

private theorem conflict {a b c : ℕ} {u v w z : W}
    (hz : z ∈ cycle a b c) (j : Join u (extra a b) w) (k : Join v z w) : False := by
  obtain ⟨ab, bc, ca, hz⟩ := hz
  have first : w.val a = some (.num 2) :=
    Heap.join_val (join_comm j) (by simp [extra, Heap.set_val, Heap.single_val, ab])
  have second : w.val b = some (.num 1) :=
    Heap.join_val (join_comm j) (by simp [extra, Heap.set_val])
  rcases hz with rfl | rfl | rfl
  · have zero : w.val a = some (.num 0) :=
      Heap.join_val (join_comm k) (by unfold edge; simp [Heap.set_val, Heap.single_val, ab])
    simp [zero] at first
  · have zero : w.val b = some (.num 0) :=
      Heap.join_val (join_comm k) (by unfold edge; simp [Heap.set_val, Heap.single_val, bc])
    simp [zero] at second
  · have one : w.val a = some (.num 1) :=
      Heap.join_val (join_comm k) (by unfold edge; simp [Heap.set_val])
    simp [one] at first

theorem precise : Silmaril.SSA.FixIgnores.Precise wide := by
  apply (precise_iff _).mpr
  rintro γ p q u v w (hp | ⟨_, rfl⟩) (hq | ⟨_, rfl⟩) j k
  · exact (precise_iff _).mp StandardReset.precise γ p q u v w hp hq j k
  · exact (conflict hp k j).elim
  · exact (conflict hq j k).elim
  · rfl

theorem same : inv held triangle = header := by
  have pred : held.star triangle = held.star wide := by
    apply Assn.ext
    intro γ
    ext w
    constructor
    · rintro ⟨p, q, hp, hq, j⟩
      exact ⟨p, q, hp, .inl hq, j⟩
    · rintro ⟨p, q, hp, (hq | ⟨ne, rfl⟩), j⟩
      · exact ⟨p, q, hp, hq, j⟩
      have a := Finset.disjoint_left.mp (Heap.join_iff.mp j).1
      cases hp
      exact (a (Heap.mem_dom_of_eq_some (v := .num 0) (by simp [Heap.single_val]))
        (Heap.mem_dom_of_eq_some (a := γ.1.1.1.2) (v := .num 2)
          (by simp [extra, Heap.set_val, Heap.single_val, ne]))).elim
  exact congrArg (fun P => LTyR.arr U P Fx.none) pred

def root : W := Heap.single 0 (.num 0)
def whole : W := root.union (edge 1 2)

theorem joined : Join root (edge 1 2) whole := by
  apply Heap.join_iff.mpr
  refine ⟨?_,rfl⟩
  change Disjoint (insert 0 ∅ : Finset ℕ) (insert 2 (insert 1 ∅))
  simp

theorem member : edge 1 2 ∈ triangle.sat (sample, .unit) :=
  ⟨by decide, by decide, by decide, .inr (.inl rfl)⟩

theorem inhabited : whole ∈ header.at sample .unit :=
  ⟨root, _, rfl, .inl member, joined⟩

end SSA.StandardResetLoop.Proofs
