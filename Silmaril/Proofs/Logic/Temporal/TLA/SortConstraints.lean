module

public import Silmaril.Logic.Temporal.TLA.SortConstraints.Defs

/-! Proofs that `solve` is sound and complete against enumerating `admissible`. -/

public section

namespace Silmaril.Proofs.Logic.Temporal.TLA.SortConstraints

open Silmaril.Logic.Temporal.TLA.SortConstraints

variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem mem_assignments {all : List α} :
    ∀ {n : Nat} {assignment : List α},
      assignment ∈ assignments all n ↔ assignment.length = n ∧ ∀ x ∈ assignment, x ∈ all
  | 0, assignment => by cases assignment <;> simp [assignments]
  | n + 1, [] => by simp [assignments]
  | n + 1, x :: xs => by
    simp only [assignments, List.mem_flatMap, List.mem_map, List.cons.injEq, List.length_cons,
      List.mem_cons, forall_eq_or_imp, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨rest, hrest, y, hy, rfl, rfl⟩
      exact ⟨(mem_assignments.mp hrest).1, hy, (mem_assignments.mp hrest).2⟩
    · rintro ⟨hlen, hx, hxs⟩
      exact ⟨xs, mem_assignments.mpr ⟨hlen, hxs⟩, x, hx, rfl, rfl⟩

theorem mem_admissible {all : List α} {n : Nat} {cs : List (Constraint α)} {assignment : List α} :
    assignment ∈ admissible all n cs ↔
      (assignment.length = n ∧ ∀ x ∈ assignment, x ∈ all) ∧ ∀ c ∈ cs, c.Holds assignment := by
  simp only [admissible, List.mem_filter, decide_eq_true_eq, mem_assignments]

/-! ## Narrowing -/

theorem length_refine (cs : List (Constraint α)) (domains : List (List α)) :
    (refine cs domains).length = domains.length := by
  simp [refine]

theorem getElem?_refine (cs : List (Constraint α)) (domains : List (List α)) (i : Nat) :
    (refine cs domains)[i]? =
      domains[i]?.map (fun d => d.filter fun x => cs.all (·.allows domains i x)) := by
  simp [refine, List.getElem?_mapIdx]

theorem length_narrow (cs : List (Constraint α)) :
    ∀ (fuel : Nat) (domains : List (List α)), (narrow cs fuel domains).length = domains.length
  | 0, _ => rfl
  | fuel + 1, domains => by
    simp only [narrow]
    split
    · rfl
    · rw [length_narrow cs fuel, length_refine]

omit [DecidableEq α] in
private theorem size_cons (d : List α) (rest : List (List α)) : size (d :: rest) = d.length + size rest := by
  simp [size]

omit [DecidableEq α] in
private theorem size_filter_le :
    ∀ (domains : List (List α)) (keep : Nat → α → Bool),
      size (domains.mapIdx fun i d => d.filter (keep i)) ≤ size domains
  | [], _ => by simp [size]
  | d :: rest, keep => by
    rw [List.mapIdx_cons, size_cons, size_cons]
    have := size_filter_le rest (fun i => keep (i + 1))
    have := List.length_filter_le (keep 0) d
    omega

omit [DecidableEq α] in
private theorem eq_of_size_filter_eq :
    ∀ (domains : List (List α)) (keep : Nat → α → Bool),
      size (domains.mapIdx fun i d => d.filter (keep i)) = size domains →
        (domains.mapIdx fun i d => d.filter (keep i)) = domains
  | [], _, _ => rfl
  | d :: rest, keep, h => by
    rw [List.mapIdx_cons, size_cons, size_cons] at h
    rw [List.mapIdx_cons]
    have hrest := size_filter_le rest (fun i => keep (i + 1))
    have hd := List.length_filter_le (keep 0) d
    have hd' : (d.filter (keep 0)).length = d.length := by omega
    rw [List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp hd'),
      eq_of_size_filter_eq rest (fun i => keep (i + 1)) (by omega)]

theorem size_refine_lt (cs : List (Constraint α)) (domains : List (List α))
    (h : refine cs domains ≠ domains) : size (refine cs domains) < size domains := by
  have hle := size_filter_le domains fun i x => cs.all (·.allows domains i x)
  refine Nat.lt_of_le_of_ne hle fun heq => h ?_
  exact eq_of_size_filter_eq domains _ heq

/-- With more fuel than sorts left, narrowing reaches a fixed point. -/
theorem refine_narrow (cs : List (Constraint α)) :
    ∀ (fuel : Nat) (domains : List (List α)), size domains < fuel →
      refine cs (narrow cs fuel domains) = narrow cs fuel domains
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, domains, h => by
    simp only [narrow]
    split
    · assumption
    · next hne =>
      have := size_refine_lt cs domains hne
      exact refine_narrow cs fuel _ (by omega)

/-- Every domain contains the sort of a fixed assignment. -/
def Covers (assignment : List α) (domains : List (List α)) : Prop :=
  domains.length = assignment.length ∧
    ∀ (i : Nat) (x : α), assignment[i]? = some x → ∃ d : List α, domains[i]? = some d ∧ x ∈ d

omit [DecidableEq α] in
private theorem getD_of_covers {assignment : List α} {domains : List (List α)}
    (hcover : Covers assignment domains) {i : Nat} {x : α} (hx : assignment[i]? = some x) :
    x ∈ domains.getD i [] := by
  obtain ⟨d, hd, hxd⟩ := hcover.2 i x hx
  simpa [List.getD_eq_getElem?_getD, hd] using hxd

/-- Narrowing never removes the sort of a satisfying assignment. -/
theorem covers_refine {cs : List (Constraint α)} {assignment : List α} {domains : List (List α)}
    (hsat : ∀ c ∈ cs, c.Holds assignment) (hcover : Covers assignment domains) :
    Covers assignment (refine cs domains) := by
  refine ⟨(length_refine cs domains).trans hcover.1, fun i x hx => ?_⟩
  obtain ⟨d, hd, hxd⟩ := hcover.2 i x hx
  refine ⟨_, by rw [getElem?_refine, hd]; rfl, List.mem_filter.mpr ⟨hxd, ?_⟩⟩
  rw [List.all_eq_true]
  intro c hc
  have hold := hsat c hc
  cases c with
  | fixed k sort =>
    simp only [Constraint.Holds] at hold
    by_cases hk : k = i
    · subst hk
      rw [hx] at hold
      cases hold
      simp [Constraint.allows]
    · simp [Constraint.allows, hk]
  | same k l =>
    simp only [Constraint.Holds] at hold
    simp only [Constraint.allows, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq]
    constructor
    · by_cases hk : k = i
      · subst hk
        exact Or.inr (getD_of_covers hcover (hold.2 ▸ hx))
      · exact Or.inl hk
    · by_cases hl : l = i
      · subst hl
        exact Or.inr (getD_of_covers hcover (hold.2.symm ▸ hx))
      · exact Or.inl hl

theorem covers_narrow {cs : List (Constraint α)} {assignment : List α}
    (hsat : ∀ c ∈ cs, c.Holds assignment) :
    ∀ (fuel : Nat) (domains : List (List α)), Covers assignment domains →
      Covers assignment (narrow cs fuel domains)
  | 0, _, h => h
  | fuel + 1, domains, h => by
    simp only [narrow]
    split
    · exact h
    · exact covers_narrow hsat fuel _ (covers_refine hsat h)

/-- At a fixed point, every remaining sort is allowed by every constraint. -/
theorem allows_of_fixed {cs : List (Constraint α)} {domains : List (List α)}
    (hfix : refine cs domains = domains) {i : Nat} {d : List α} (hd : domains[i]? = some d)
    {x : α} (hx : x ∈ d) {c : Constraint α} (hc : c ∈ cs) : c.allows domains i x = true := by
  have h := congrArg (·[i]?) hfix
  simp only [getElem?_refine, hd, Option.map_some, Option.some.injEq] at h
  exact List.all_eq_true.mp (List.filter_eq_self.mp h x hx) c hc

/-! ## Picking -/

theorem pick_spec {all : List α} :
    ∀ {domains : List (List α)} {assignment : List α}, pick all domains = some assignment →
      (assignment.length = domains.length ∧ ∀ x ∈ assignment, x ∈ all) ∧
        ∀ i : Nat, assignment[i]? = domains[i]?.bind fun (d : List α) => all.find? fun x => decide (x ∈ d)
  | [], assignment, h => by
    simp only [pick, Option.some.injEq] at h
    subst h
    simp
  | d :: rest, assignment, h => by
    simp only [pick, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, xs, hxs, rfl⟩ := h
    obtain ⟨⟨hlen, hall⟩, hget⟩ := pick_spec hxs
    refine ⟨⟨by simp [hlen], ?_⟩, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_of_find?_eq_some hx
      · exact hall y hy
    · intro i
      cases i with
      | zero => simp [hx]
      | succ i => simpa using hget i

theorem pick_isSome {all : List α} :
    ∀ {domains : List (List α)}, (∀ d ∈ domains, ∃ x ∈ all, x ∈ d) → (pick all domains).isSome
  | [], _ => rfl
  | d :: rest, h => by
    obtain ⟨x, hx, hxd⟩ := h d (List.mem_cons_self ..)
    have hfind : (all.find? fun z => decide (z ∈ d)).isSome := List.find?_isSome.mpr ⟨x, hx, by simpa using hxd⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hfind
    obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp
      (pick_isSome fun d' hd' => h d' (List.mem_cons_of_mem _ hd'))
    simp [pick, hy, hys]

/-! ## Soundness and completeness -/

/-- Anything `solve` returns is an admissible assignment. -/
theorem solve_sound {all : List α} {n : Nat} {cs : List (Constraint α)} {assignment : List α}
    (h : solve all n cs = some assignment) : assignment ∈ admissible all n cs := by
  simp only [solve, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨picked, hpick, hcheck⟩ := h
  split at hcheck
  · next hsat =>
    cases hcheck
    obtain ⟨⟨hlen, hall⟩, _⟩ := pick_spec hpick
    refine mem_admissible.mpr ⟨⟨?_, hall⟩, hsat⟩
    rw [hlen, length_narrow, List.length_replicate]
  · cases hcheck

omit [DecidableEq α] in
private theorem size_replicate (n : Nat) (all : List α) :
    size (List.replicate n all) = n * all.length := by
  simp [size, List.map_replicate, List.sum_replicate_nat]

/-- If some enumerated assignment satisfies the constraints, `solve` finds one. -/
theorem solve_complete {all : List α} {n : Nat} {cs : List (Constraint α)} {witness : List α}
    (h : witness ∈ admissible all n cs) : (solve all n cs).isSome := by
  obtain ⟨⟨hlen, hall⟩, hsat⟩ := mem_admissible.mp h
  let narrowed := narrow cs (n * all.length + 1) (List.replicate n all)
  have hinit : Covers witness (List.replicate n all) := by
    refine ⟨by simp [hlen], fun i x hx => ⟨all, ?_, hall x (List.mem_of_getElem? hx)⟩⟩
    have : i < n := hlen ▸ (List.getElem?_eq_some_iff.mp hx).1
    simp [this]
  have hcover : Covers witness narrowed := covers_narrow hsat _ _ hinit
  have hfix : refine cs narrowed = narrowed :=
    refine_narrow cs _ _ (by rw [size_replicate]; omega)
  have hnonempty : ∀ d ∈ narrowed, ∃ x ∈ all, x ∈ d := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    have hi' : i < witness.length := hcover.1 ▸ hi
    obtain ⟨d', hd', hxd⟩ := hcover.2 i _ (List.getElem?_eq_getElem hi')
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hd'
    exact ⟨_, hall _ (List.getElem_mem hi'), hd' ▸ hxd⟩
  obtain ⟨picked, hpick⟩ := Option.isSome_iff_exists.mp (pick_isSome hnonempty)
  obtain ⟨_, hget⟩ := pick_spec hpick
  -- The sort picked at a position the witness covers.
  have hpicked : ∀ (i : Nat) (x : α), witness[i]? = some x → ∃ (d : List α) (y : α), narrowed[i]? = some d ∧
      picked[i]? = some y ∧ y ∈ d ∧ (all.find? fun z => decide (z ∈ d)) = some y := by
    intro i x hx
    obtain ⟨d, hd, hxd⟩ := hcover.2 i x hx
    have hfind : (all.find? fun z => decide (z ∈ d)).isSome :=
      List.find?_isSome.mpr ⟨x, hall x (List.mem_of_getElem? hx), by simpa using hxd⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hfind
    exact ⟨d, y, hd, by rw [hget, hd]; exact hy, by simpa using List.find?_some hy, hy⟩
  have hholds : ∀ c ∈ cs, c.Holds picked := by
    intro c hc
    have hold := hsat c hc
    cases c with
    | fixed k sort =>
      simp only [Constraint.Holds] at hold ⊢
      obtain ⟨d, y, hd, hy, hyd, _⟩ := hpicked k sort hold
      have := allows_of_fixed hfix hd hyd hc
      simp only [Constraint.allows, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at this
      rw [hy, this]
    | same k l =>
      simp only [Constraint.Holds] at hold ⊢
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hold.1
      obtain ⟨dk, yk, hdk, hyk, _, hfk⟩ := hpicked k x hx
      obtain ⟨dl, yl, hdl, hyl, _, hfl⟩ := hpicked l x (hold.2 ▸ hx)
      have hsame : ∀ z, z ∈ dk ↔ z ∈ dl := by
        intro z
        constructor
        · intro hz
          have := allows_of_fixed hfix hdk hz hc
          simp only [Constraint.allows, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
            decide_eq_true_eq] at this
          simpa [List.getD_eq_getElem?_getD, hdl] using this.1
        · intro hz
          have := allows_of_fixed hfix hdl hz hc
          simp only [Constraint.allows, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
            decide_eq_true_eq] at this
          simpa [List.getD_eq_getElem?_getD, hdk] using this.2
      have hpred : (fun z => decide (z ∈ dk)) = (fun z => decide (z ∈ dl)) :=
        funext fun z => decide_eq_decide.mpr (hsame z)
      have : yk = yl := by
        rw [hpred] at hfk
        exact Option.some.inj (hfk.symm.trans hfl)
      rw [hyk, hyl, this]
      exact ⟨rfl, rfl⟩
  have hpick' : pick all (narrow cs (n * all.length + 1) (List.replicate n all)) = some picked :=
    hpick
  simpa [solve, hpick'] using hholds

/-- `solve` decides the enumerated question. -/
theorem solve_isSome_iff {all : List α} {n : Nat} {cs : List (Constraint α)} :
    (solve all n cs).isSome ↔ admissible all n cs ≠ [] := by
  constructor
  · intro h
    obtain ⟨assignment, hs⟩ := Option.isSome_iff_exists.mp h
    exact List.ne_nil_of_mem (solve_sound hs)
  · intro h
    obtain ⟨witness, hw⟩ := List.exists_mem_of_ne_nil _ h
    exact solve_complete hw

end Silmaril.Proofs.Logic.Temporal.TLA.SortConstraints
