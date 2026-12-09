module

public import Silmaril.Semantics.MaurerWP.Footprint.Defs
public import Silmaril.Semantics.MaurerWP.Thms

public section

namespace Silmaril.Semantics.MaurerWP.Proofs

universe u v j
variable {α : Type u} {σ : Type v} {ι : Type j}
variable {m n : Model α σ} {w : List α} {s t x : σ} {a : α}
variable {d : ι → Request α σ}

theorem visits_cons (m : Model α σ) (b : α) (w : List α) (s : σ) (a : α) (x : σ) :
    Visits m (b :: w) s a x ↔
      (b = a ∧ s = x) ∨ ∃ y, m b s = some y ∧ Visits m w y a x := by
  constructor
  · rintro ⟨p, q, e, r⟩
    cases p with
    | nil => exact .inl ⟨(List.cons.inj e).1, Option.some.inj r⟩
    | cons c p =>
      obtain ⟨rfl, h⟩ := List.cons.inj e
      obtain ⟨y, step, rest⟩ := (run_cons_some ..).mp r
      exact .inr ⟨y, step, p, q, h, rest⟩
  · rintro (⟨rfl, rfl⟩ | ⟨y, step, p, q, rfl, rest⟩)
    · exact ⟨[], w, rfl, rfl⟩
    · exact ⟨b :: p, q, rfl, (run_cons_some ..).mpr ⟨y, step, rest⟩⟩

/-- Agreement along a run suffices even if it ends in undefined behavior. -/
theorem run_agree (h : ∀ a x, Visits m w s a x → n a x = m a x) :
    run n w s = run m w s := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    rw [run_cons, run_cons, h b s ⟨[], w, rfl, rfl⟩]
    cases e : m b s with
    | none => rfl
    | some y =>
      exact ih (fun a x v => h a x ((visits_cons ..).mpr (.inr ⟨y, e, v⟩)))

/-- A successful submodel follows the same prefixes as its reference. -/
theorem visited_step (h : Submodel n m) (r : run n w s = some t)
    (v : Visits m w s a x) : ∃ y, n a x = some y ∧ m a x = some y := by
  obtain ⟨p, q, rfl, reach⟩ := v
  obtain ⟨z, pre, rest⟩ := (run_append_some ..).mp r
  have eq : z = x := Option.some.inj ((h.run pre).symm.trans reach)
  subst z
  obtain ⟨y, step, _⟩ := (run_cons_some ..).mp rest
  exact ⟨y, step, h a x y step⟩

theorem restrict_step (m : Model α σ) (keep : α → σ → Prop) (a : α) (x y : σ) :
    restrict m keep a x = some y ↔ keep a x ∧ m a x = some y := by
  by_cases h : keep a x <;> simp [restrict, h]

theorem restrict_submodel (m : Model α σ) (keep : α → σ → Prop) :
    Submodel (restrict m keep) m := fun _ _ _ e => ((restrict_step ..).mp e).2

theorem run_restrict (m : Model α σ) (keep : α → σ → Prop) (w : List α) (s t : σ) :
    run (restrict m keep) w s = some t ↔
      run m w s = some t ∧ ∀ a x, Visits m w s a x → keep a x := by
  constructor
  · intro r
    have h := restrict_submodel m keep
    refine ⟨h.run r, fun a x v => ?_⟩
    obtain ⟨y, step, _⟩ := visited_step h r v
    exact ((restrict_step ..).mp step).1
  · rintro ⟨r, h⟩
    exact (run_agree (fun a x v => ite_eq_left (h a x v))).trans r

theorem least_below (h : Submodel n m) (sat : Satisfies n d) :
    Submodel (least m d) n := by
  intro a x y step
  obtain ⟨⟨i, v⟩, eq⟩ := (restrict_step ..).mp step
  obtain ⟨t, r, _⟩ := sat i
  obtain ⟨z, hn, hm⟩ := visited_step h r v
  exact hn.trans (hm.symm.trans eq)

theorem least_defined (sat : Satisfies m d) (a : α) (x : σ) :
    (∃ y, least m d a x = some y) ↔ footprint m d a x := by
  constructor
  · rintro ⟨y, e⟩
    exact ((restrict_step ..).mp e).1
  · rintro ⟨i, v⟩
    obtain ⟨t, r, _⟩ := sat i
    obtain ⟨y, e, _⟩ := visited_step (Submodel.refl m) r v
    exact ⟨y, (restrict_step ..).mpr ⟨⟨i, v⟩, e⟩⟩

theorem mem_iff_visits (r : run m w s = some t) (a : α) :
    a ∈ w ↔ ∃ x, Visits m w s a x := by
  constructor
  · intro h
    obtain ⟨p, q, eq⟩ := List.append_of_mem h
    rw [eq] at r
    obtain ⟨x, pre, _⟩ := (run_append_some ..).mp r
    exact ⟨x, p, q, eq, pre⟩
  · rintro ⟨x, p, q, rfl, _⟩
    simp

theorem run_mask (m : Model α σ) (enabled : α → Prop) (w : List α) (s t : σ) :
    run (mask m enabled) w s = some t ↔
      run m w s = some t ∧ ∀ a ∈ w, enabled a := by
  rw [mask, run_restrict]
  constructor
  · rintro ⟨r, h⟩
    refine ⟨r, fun a ha => ?_⟩
    obtain ⟨x, v⟩ := (mem_iff_visits r a).mp ha
    exact h a x v
  · rintro ⟨r, h⟩
    exact ⟨r, fun a x v => h a ((mem_iff_visits r a).mpr ⟨x, v⟩)⟩

theorem mem_trace (m : Model α σ) (w : List α) (s : σ) (a : α) (x : σ) :
    (a, x) ∈ trace m w s ↔ Visits m w s a x := by
  induction w generalizing s with
  | nil => simp [trace, Visits]
  | cons b w ih =>
    rw [visits_cons]
    cases e : m b s <;> simp [trace, e, ih, eq_comm]

theorem finiteLeast_eq [DecidableEq α] [DecidableEq σ]
    (m : Model α σ) (d : ι → Request α σ) (indices : List ι) (covers : ∀ i, i ∈ indices) :
    finiteLeast m d indices = least m d := by
  classical
  funext a x
  simp only [finiteLeast, List.mem_flatMap, covers, true_and, mem_trace, least, restrict,
    footprint]
  rfl

end Silmaril.Semantics.MaurerWP.Proofs
