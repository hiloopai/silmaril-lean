module

public import Silmaril.Proofs.SSA.RAHistoryCompression.Log

public section

namespace SSA.RAF.Proofs

variable {I A : Type} [DecidableEq A] {J K : Archive A} {x y : A}
  {U V W : RA.View A} {a t : ℕ} {v : Val A}

private theorem push_comm (h : y ≠ x) (s t : ℕ) (p q : Payload A) :
    push (push J U x t p) V y s q = push (push J V y s q) U x t p := by
  funext z
  by_cases hx : z = x
  · subst z; simp [push_other _ _ h.symm]
  by_cases hy : z = y
  · subst z; simp [push_other _ _ h]
  · simp [push_other _ _ hx, push_other _ _ hy]

private theorem move_push {e : Event A} (step : FullStep J V e K W)
    (h : e.address ≠ x) (U : RA.View A) (t : ℕ) (p : Payload A) :
    K x = J x ∧ FullStep (push J U x t p) V e (push K U x t p) W := by
  cases step with
  | @read y b P hl hr =>
    change y ≠ x at h
    exact ⟨rfl, .read (by rwa [push_other _ _ h]) (by rwa [push_other _ _ h])⟩
  | @write y b r hl hw =>
    change y ≠ x at h
    rw [← push_comm h]
    exact ⟨push_other _ _ h.symm .., .write (by rwa [push_other _ _ h])
      (by rwa [push_other _ _ h])⟩
  | @free y r hl hw =>
    change y ≠ x at h
    rw [← push_comm h]
    exact ⟨push_other _ _ h.symm .., .free (by rwa [push_other _ _ h])
      (by rwa [push_other _ _ h])⟩
  | @alloc y a r b he hw hw' =>
    change y ≠ x at h
    have fresh : push J U x t p y = .empty := (push_other _ _ h ..).trans he
    obtain ⟨hw₁, hw₂⟩ := (alloc_times (U := V) fresh).mpr ((alloc_times he).mp ⟨hw, hw'⟩)
    unfold initAt
    rw [← push_comm h, ← push_comm h]
    exact ⟨by rw [push_other _ _ h.symm, push_other _ _ h.symm], .alloc fresh hw₁ hw₂⟩

variable [DecidableEq I] {T S : Table I A} {i j : I} {es : List (Label I A)}

omit [DecidableEq A] in
private theorem insert_comm (h : j ≠ i) (U V : RA.View A) :
    (T.insert i U).insert j V = (T.insert j V).insert i U := by
  apply FMap.ext_val
  funext k
  by_cases hi : k = i
  · subst k; simp [h.symm]
  by_cases hj : k = j
  · subst k; simp [h]
  · simp [hi, hj]

omit [DecidableEq A] in
private theorem insert_twice (T : Table I A) (i : I) (U V : RA.View A) :
    (T.insert i U).insert i V = T.insert i V := by
  apply FMap.ext_val
  funext k
  by_cases h : k = i <;> simp [h]

private theorem move_past_trace (run : Trace FullStep J T es K S)
    (ind : ∀ l ∈ es, l.independent i x) (U : RA.View A) (t : ℕ) (p : Payload A) :
    K x = J x ∧ S.val i = T.val i ∧
      Trace FullStep (push J U x t p) (T.insert i (U.set x t)) es
        (push K U x t p) (S.insert i (U.set x t)) := by
  induction run with
  | nil => exact ⟨rfl, rfl, .nil⟩
  | act hv step tail ih =>
    obtain ⟨hi, hx⟩ := ind _ (List.mem_cons_self ..)
    obtain ⟨he, step'⟩ := move_push step hx U t p
    obtain ⟨he', hi', run'⟩ := ih (fun _ hl => ind _ (List.mem_cons_of_mem _ hl))
    rw [← insert_comm hi] at run'
    exact ⟨he'.trans he, hi'.trans (FMap.val_insert_of_ne _ hi.symm _),
      .act ((FMap.val_insert_of_ne _ hi _).trans hv) step' run'⟩
  | fork hv hf tail ih =>
    obtain ⟨hi, hj⟩ := ind _ (List.mem_cons_self ..)
    obtain ⟨he', hi', run'⟩ := ih (fun _ hl => ind _ (List.mem_cons_of_mem _ hl))
    rw [← insert_comm hj] at run'
    exact ⟨he', hi'.trans (FMap.val_insert_of_ne _ hj.symm _),
      .fork ((FMap.val_insert_of_ne _ hi _).trans hv) ((FMap.val_insert_of_ne _ hj _).trans hf) run'⟩

theorem collapse_initialization (parent : T.val i = some U) (hx : J x = .empty)
    (ha : (J x).writes (U.ts x) a)
    (gap : Trace FullStep (push J U x a .allocated) (T.insert i (U.set x a)) es K S)
    (ind : ∀ l ∈ es, l.independent i x) (ht : (K x).writes ((U.set x a).ts x) t) :
    S.val i = some (U.set x a) ∧
      Trace FullStep J T (.act i (.alloc x v) :: es)
        (push K (U.set x a) x t (.data v)) (S.insert i ((U.set x a).set x t)) := by
  obtain ⟨hx', hi, run⟩ := move_past_trace gap ind (U.set x a) t (.data v)
  rw [hx'] at ht
  rw [insert_twice] at run
  exact ⟨hi.trans (FMap.val_insert_self ..), .act parent (.alloc hx ha ht) run⟩

end SSA.RAF.Proofs
