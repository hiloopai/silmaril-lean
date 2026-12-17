module

public import Silmaril.SSA.RAInterference.Defs

/-! Residual placements and the structural concrete rules. -/

@[expose] public section

namespace SSA.RAInterference.Proofs

open RADKL RARelease.Sequence

variable {n : ℕ} {V X Y : Type} {μ θ ρ : Mem n V} {d m e : Msg n V}
  {a b c w : View n} {xs ys : List (Transition n V)} {p q : Prog n V X} {x : X}

theorem mem_add : d ∈ extend μ m ↔ d = m ∨ d ∈ μ := by
  classical exact Finset.mem_insert

theorem old_mem : μ ⊆ extend μ m := fun _ h => mem_add.mpr (.inr h)
theorem new_mem : m ∈ extend μ m := mem_add.mpr (.inl rfl)

theorem unique (v : ValidMem μ) (hd : d ∈ μ) (hm : m ∈ μ)
    (key : d.loc = m.loc) (time : d.time = m.time) : d = m := by
  by_contra ne
  rcases v.apart d hd m hm key ne with h | h
  · exact (v.segment _ hm).not_ge (time ▸ h)
  · exact (v.segment _ hd).not_ge (time.symm ▸ h)

theorem more (le : μ ⊆ ρ) (h : Down μ a) : Down ρ a := fun i =>
  let ⟨m, hit, rest⟩ := h i
  ⟨m, le hit, rest⟩

theorem join_down (h : Down μ a) (k : Down μ b) : Down μ (a ⊔ b) := by
  intro i
  rcases le_total (a i) (b i) with l | l
  · obtain ⟨m, hit, key, eq, low⟩ := k i
    exact ⟨m, hit, key, eq.trans (max_eq_right l).symm, low.trans le_sup_right⟩
  · obtain ⟨m, hit, key, eq, low⟩ := h i
    exact ⟨m, hit, key, eq.trans (max_eq_left l).symm, low.trans le_sup_left⟩

theorem bounds (h : Placed w x p a xs) :
    a ≤ w ∧ ∀ s ∈ xs, s.1 ⊆ s.2 ∧ ∀ d ∈ s.2, d ∉ s.1 → a ≤ d.view ∧ d.view ≤ w := by
  induction h with
  | done le => exact ⟨le, by simp⟩
  | skip _ ih =>
    refine ⟨ih.1, fun s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨le_rfl, fun _ yes no => (no yes).elim⟩
    · exact ih.2 s hs
  | get _ _ _ _ ih =>
    refine ⟨le_sup_left.trans ih.1, fun s hs => ⟨(ih.2 s hs).1, fun d hd nd => ?_⟩⟩
    obtain ⟨l, r⟩ := (ih.2 s hs).2 d hd nd
    exact ⟨le_sup_left.trans l, r⟩
  | @put a μ ρ xs k m _ le _ ih =>
    refine ⟨le.trans ih.1, fun s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · obtain ⟨sub, rest⟩ := ih.2 (extend μ m, ρ) (by simp)
      refine ⟨old_mem.trans sub, fun d hd nd => ?_⟩
      by_cases eq : d = m
      · subst d; exact ⟨le, ih.1⟩
      · obtain ⟨l, r⟩ := rest d hd (fun hit => (mem_add.mp hit).elim eq nd)
        exact ⟨le.trans l, r⟩
    · obtain ⟨sub, rest⟩ := ih.2 s (List.mem_cons_of_mem _ hs)
      exact ⟨sub, fun d hd nd => ⟨le.trans (rest d hd nd).1, (rest d hd nd).2⟩⟩

theorem grows (h : Placed w x p a ((μ, ρ) :: xs)) : μ ⊆ ρ :=
  ((bounds h).2 (μ, ρ) (by simp)).1

theorem relax (h : Placed w x p a xs) (lo : b ≤ a) (hi : w ≤ c) : Placed c x p b xs := by
  induction h generalizing b with
  | done le => exact .done (lo.trans (le.trans hi))
  | skip _ ih => exact .skip (ih lo)
  | get m hit can _ ih => exact .get m hit ((lo _).trans can) (ih (sup_le_sup_right lo _))
  | put m new le _ ih => exact .put m new (lo.trans le) (ih le_rfl)

def thenDo (p : Prog n V X) (k : X → Prog n V Y) : Prog n V Y :=
  match p with
  | .ret y => k y
  | .get i f => .get i (fun v => thenDo (f v) k)
  | .put i v r => .put i v (thenDo r k)

theorem append {k : X → Prog n V Y} {y : Y} (l : Placed b x p a xs)
    (r : Placed w y (k x) c ys) (le : b ≤ c) : Placed w y (thenDo p k) a (xs ++ ys) := by
  induction l with
  | done low => exact relax r (low.trans le) le_rfl
  | skip _ ih => exact .skip ih
  | get m hit low _ ih => exact .get m hit low ih
  | put m new low _ ih => exact .put m new low ih

theorem prefix_edit {us vs : List (Transition n V)}
    (edit : ∀ (q : Prog n V X) b, Placed w x q b us → Placed w x q b vs)
    (h : Placed w x p a (xs ++ us)) : Placed w x p a (xs ++ vs) := by
  generalize eq : xs ++ us = zs at h
  induction h generalizing xs with
  | done le =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp eq
    exact edit _ _ (.done le)
  | skip t ih =>
    cases xs with
    | nil => rw [List.nil_append] at eq; subst us; exact edit _ _ (.skip t)
    | cons _ _ => obtain ⟨rfl, e⟩ := List.cons.inj eq; exact .skip (ih e)
  | get m hit can t ih =>
    cases xs with
    | nil => rw [List.nil_append] at eq; subst us; exact edit _ _ (.get m hit can t)
    | cons _ _ => obtain ⟨rfl, _⟩ := List.cons.inj eq; exact .get m hit can (ih eq)
  | put m new le t ih =>
    cases xs with
    | nil => rw [List.nil_append] at eq; subst us; exact edit _ _ (.put m new le t)
    | cons _ tail =>
      obtain ⟨rfl, e⟩ := List.cons.inj eq
      exact .put m new le (ih (xs := (_, _) :: tail) (congrArg (List.cons _) e))

theorem mumble (h : Placed w x p a ((μ, θ) :: (θ, ρ) :: xs)) :
    Placed w x p a ((μ, ρ) :: xs) := by
  generalize eq : (μ, θ) :: (θ, ρ) :: xs = zs at h
  induction h generalizing μ with
  | done => cases eq
  | skip t => cases eq; exact t
  | get m hit can _ ih => cases eq; exact .get m hit can (ih rfl)
  | put m new le _ ih => cases eq; exact .put m new le (ih rfl)

end SSA.RAInterference.Proofs
