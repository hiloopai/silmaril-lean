module

public import Silmaril.Cerberus.Bmc.Cat.Closure.Defs

public section

namespace Silmaril.Cerberus.Bmc.Cat.Proofs

@[simp] theorem tabulate_apply {n : Nat} (r : Matrix n) (a b : Fin n) :
    tabulate r a b = r a b := by simp [tabulate]

theorem mem_vertices {n : Nat} (a : Fin n) : a ∈ vertices n :=
  List.mem_ofFn.mpr ⟨a, rfl⟩

private theorem step_iff {n : Nat} (r : Matrix n) (a k b : Fin n) :
    (tabulate (r.through k)).Holds a b ↔ r.Holds a b ∨ (r.Holds a k ∧ r.Holds k b) := by
  simp [Matrix.Holds, Matrix.through]

private theorem close_extends {n : Nat} (r : Matrix n) (ks : List (Fin n)) {a b : Fin n}
    (h : r.Holds a b) : (r.closeThrough ks).Holds a b := by
  induction ks with
  | nil => simpa [Matrix.closeThrough, Matrix.Holds] using h
  | cons k ks ih => exact (step_iff (r.closeThrough ks) a k b).mpr (.inl ih)

private theorem close_sound {n : Nat} (r : Matrix n) (ks : List (Fin n)) {a b : Fin n}
    (h : (r.closeThrough ks).Holds a b) : Relation.TransGen r.Holds a b := by
  induction ks generalizing a b with
  | nil => exact .single (by simpa [Matrix.closeThrough, Matrix.Holds] using h)
  | cons k ks ih =>
    rcases (step_iff (r.closeThrough ks) a k b).mp h with h | ⟨ha, hb⟩
    · exact ih h
    · exact (ih ha).trans (ih hb)

-- Eliminating a new pivot preserves closure under all previously eliminated pivots.
private theorem close_at {n : Nat} (r : Matrix n) (ks : List (Fin n))
    {a k b : Fin n} (hk : k ∈ ks) (ha : (r.closeThrough ks).Holds a k)
    (hb : (r.closeThrough ks).Holds k b) : (r.closeThrough ks).Holds a b := by
  induction ks generalizing a k b with
  | nil => simp at hk
  | cons p ps ih =>
    let s := r.closeThrough ps
    apply (step_iff s a p b).mpr
    rcases List.mem_cons.mp hk with rfl | hk
    · have left : s.Holds a k := ((step_iff s a k k).mp ha).elim id And.left
      have right : s.Holds k b := ((step_iff s k k b).mp hb).elim id And.right
      exact .inr ⟨left, right⟩
    · rcases (step_iff s a p k).mp ha with ha | ⟨hap, hpk⟩
      · rcases (step_iff s k p b).mp hb with hb | ⟨hkp, hpb⟩
        · exact .inl (ih hk ha hb)
        · exact .inr ⟨ih hk ha hkp, hpb⟩
      · rcases (step_iff s k p b).mp hb with hb | ⟨_, hpb⟩
        · exact .inr ⟨hap, ih hk hpk hb⟩
        · exact .inr ⟨hap, hpb⟩

theorem plus_iff {n : Nat} (r : Matrix n) (a b : Fin n) :
    r.plus.Holds a b ↔ Relation.TransGen r.Holds a b := by
  refine ⟨close_sound r (vertices n), ?_⟩
  intro h
  induction h with
  | single h => exact close_extends r (vertices n) h
  | @tail k _ _ h ih =>
    exact close_at r (vertices n) (mem_vertices k) ih (close_extends r (vertices n) h)

theorem acyclic_iff {n : Nat} (r : Matrix n) :
    r.acyclic = true ↔ ∀ a, ¬ Relation.TransGen r.Holds a a := by
  simp [Matrix.acyclic, ← plus_iff, Matrix.Holds, mem_vertices]

end Silmaril.Cerberus.Bmc.Cat.Proofs
