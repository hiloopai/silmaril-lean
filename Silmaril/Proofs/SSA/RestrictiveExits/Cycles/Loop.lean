module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Behavior

/-! Partial safety and congruence on feedback, including inherited and recurrent marks. -/

@[expose] public section
namespace SSA.HeapTest

variable {𝔸 X Y : Type} [DecidableEq 𝔸] {f g : X → Cmd 𝔸 (Y ⊕ X)}
  {P : X → State 𝔸 → Prop} {U : Y → State 𝔸 → Prop}
  {x : X} {s : State 𝔸}

@[simp] theorem round_back {i j : X × State 𝔸} {b} :
    back (round f) i b j ↔ (f i.1 i.2).out b (.inr j.1, j.2) := by
  simp [back, round, liftCmd, Prod.exists, Sum.exists, scatter, Prod.ext_iff]

@[simp] theorem round_done {i : X × State 𝔸} {j : Y × State 𝔸} {b} :
    (done (round f) i).out b j ↔ (f i.1 i.2).out b (.inl j.1, j.2) := by
  simp [done, round, liftCmd, Prod.exists, Sum.exists, scatter, Prod.ext_iff]

variable (ok : ∀ x t, P x t → Safe (Sum.elim U P) t (f x))

include ok in
theorem walk_safe {i j : X × State 𝔸} {b} (a : P i.1 i.2) (p : Walk (back (round f)) i b j) :
    P j.1 j.2 := by
  induction p with
  | nil => exact a
  | cons h _ ih => exact ih (ok _ _ a _ _ _ (round_back.mp h))

include ok in
theorem loop_safe (a : P x s) : Safe U s (loop f x) := by
  rintro _ y t ⟨_, _, _, p, h, _⟩
  exact ok _ _ (walk_safe ok a p) _ _ _ (round_done.mp h)

variable (eq : ∀ x t, P x t → f x t = g x t)

include ok eq in
private theorem walk_eq {i j : X × State 𝔸} {b} (a : P i.1 i.2)
    (p : Walk (back (round f)) i b j) : Walk (back (round g)) i b j := by
  induction p with
  | nil => exact .nil
  | cons h _ ih =>
    rw [round_back] at h
    exact .cons (round_back.mpr ((eq _ _ a) ▸ h)) (ih (ok _ _ a _ _ _ h))

include ok eq in
private theorem recur_eq (a : P x s) (i : Recur (back (round f)) (x, s)) :
    Recur (back (round g)) (x, s) := by
  refine ⟨fun y => P y.1 y.2 ∧ Recur (back (round f)) y, ⟨a, i⟩, ?_⟩
  rintro _ ⟨u, v⟩
  obtain ⟨k, p, j⟩ := v.step
  exact ⟨k, walk_eq ok eq u p, walk_safe ok u p, j⟩

include ok eq in
theorem loop_eq (a : P x s) : loop f x s = loop g x s := by
  have eq' := fun x t h => (eq x t h).symm
  have ok' : ∀ x t, P x t → Safe (Sum.elim U P) t (g x) := by
    intro x t i
    unfold Safe
    rw [eq' x t i]
    exact ok x t i
  have pathsEq : paths (Subsingleton X) (back (round f)) (x, s) =
      paths (Subsingleton X) (back (round g)) (x, s) := by
    ext
    · exact ⟨walk_eq ok eq a, walk_eq ok' eq' a⟩
    · exact and_congr_right fun _ => ⟨recur_eq ok eq a, recur_eq ok' eq' a⟩
  simp only [loop, iter, ← pathsEq]
  apply Ans.congrBind
  intro b j p
  simp only [done, round, liftCmd, eq _ _ (walk_safe ok a p)]

end SSA.HeapTest
