module

public import Silmaril.Formats.TextDecoder.Partial.Defs

/-! Proofs for `Silmaril.Formats.TextDecoder.Partial.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.TextDecoder

open Silmaril.Formats.TextDecoder

variable {σ α : Type}

/-! ## Graphs -/

theorem graph_le_graph {d e : σ → Option α} : graph d ≤ graph e ↔ Extends d e :=
  Iff.rfl

theorem ofFunctional_graph (d : σ → Option α) : ofFunctional (graph d) = d := by
  funext s
  unfold ofFunctional
  by_cases he : ∃ a, graph d s a
  · rw [dite_eq_left he]
    exact (Classical.choose_spec he).symm
  · rw [dite_eq_right he]
    cases h : d s with
    | none => rfl
    | some a => exact absurd ⟨a, h⟩ he

theorem functional_iff_exists_graph {E : EncRel σ α} :
    E.Functional ↔ ∃ d : σ → Option α, graph d = E := by
  constructor
  · intro hE
    refine ⟨ofFunctional E, ?_⟩
    funext s a
    apply propext
    show ofFunctional E s = some a ↔ E s a
    unfold ofFunctional
    by_cases he : ∃ a, E s a
    · rw [dite_eq_left he]
      constructor
      · intro h
        cases h
        exact Classical.choose_spec he
      · intro h
        exact congrArg some (hE (Classical.choose_spec he) h)
    · rw [dite_eq_right he]
      exact ⟨fun h => (by cases h), fun h => absurd ⟨a, h⟩ he⟩
  · rintro ⟨d, rfl⟩
    exact EncRel.ofDecoder_functional d

theorem graph_ofFunctional {E : EncRel σ α} (hE : E.Functional) :
    graph (ofFunctional E) = E := by
  obtain ⟨d, rfl⟩ := functional_iff_exists_graph.mp hE
  rw [ofFunctional_graph]

theorem graph_injective : Function.Injective (fun d : PDec σ α => graph d.run) := by
  intro d e h
  have := congrArg ofFunctional h
  simp only [ofFunctional_graph] at this
  exact this

theorem functional_sup_graph_iff {d e : σ → Option α} :
    (graph d ⊔ graph e).Functional ↔ Compatible d e := by
  constructor
  · intro h s a b hd he
    exact h (Or.inl hd) (Or.inr he)
  · intro h s a b ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Option.some.inj (ha.symm.trans hb)
    · exact h s a b ha hb
    · exact (h s b a hb ha).symm
    · exact Option.some.inj (ha.symm.trans hb)

/-! ## Representations -/

theorem injOnDom_iff_deterministic {d : σ → Option α} :
    InjOnDom d ↔ (graph d).Deterministic := Iff.rfl

theorem injOnDom_iff_uniqueRep {d : σ → Option α} :
    InjOnDom d ↔ ∀ a ∈ covered d, UniqueRep d a := by
  constructor
  · rintro h a ⟨s, hs⟩
    exact ⟨s, hs, fun s' hs' => h hs' hs⟩
  · intro h s s' a hs hs'
    obtain ⟨t, -, ht⟩ := h a ⟨s, hs⟩
    exact (ht s hs).trans (ht s' hs').symm

theorem uniqueRep_iff_reps_eq {d : σ → Option α} {a : α} :
    UniqueRep d a ↔ ∃ s, reps d a = {s} := by
  constructor
  · rintro ⟨s, hs, hu⟩
    refine ⟨s, Set.ext fun t => ⟨fun ht => hu t ht, ?_⟩⟩
    rintro rfl
    exact hs
  · rintro ⟨s, hs⟩
    have hmem : s ∈ reps d a := by rw [hs]; rfl
    exact ⟨s, hmem, fun t ht => by
      have : t ∈ reps d a := ht
      rw [hs] at this
      exact this⟩

theorem covered_mono {d e : σ → Option α} (h : Extends d e) : covered d ⊆ covered e := by
  rintro a ⟨s, hs⟩
  exact ⟨s, h s a hs⟩

theorem dom_mono {d e : σ → Option α} (h : Extends d e) : dom d ⊆ dom e := by
  intro s hs
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
  show (e s).isSome
  rw [h s a ha]
  rfl

/-! ## Restrictions -/

theorem restrict_extends (d : σ → Option α) (S : Set σ) : Extends (restrict d S) d := by
  intro s a h
  classical
  simp only [restrict] at h
  split_ifs at h
  · exact h

theorem restrict_dom_of_extends {d e : σ → Option α} (h : Extends e d) :
    restrict d (dom e) = e := by
  funext s
  classical
  simp only [restrict]
  split_ifs with hs
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
    rw [ha, h s a ha]
  · cases he : e s with
    | none => rfl
    | some a => exact absurd (by show (e s).isSome; rw [he]; rfl) hs

theorem extends_iff_eq_restrict {d e : σ → Option α} :
    Extends e d ↔ ∃ S : Set σ, e = restrict d S := by
  constructor
  · intro h
    exact ⟨dom e, (restrict_dom_of_extends h).symm⟩
  · rintro ⟨S, rfl⟩
    exact restrict_extends d S

theorem ofFunctional_mem_iic (d : PDec σ α) (E : Set.Iic (graph d.run)) :
    PDec.of (ofFunctional E.1) ≤ d := by
  have hF : E.1.Functional := (EncRel.ofDecoder_functional d.run).anti E.2
  show graph (ofFunctional E.1) ≤ graph d.run
  rw [graph_ofFunctional hF]
  exact E.2

theorem graph_ofFunctional_iic (d : PDec σ α) (E : Set.Iic (graph d.run)) :
    graph (ofFunctional E.1) = E.1 :=
  graph_ofFunctional ((EncRel.ofDecoder_functional d.run).anti E.2)

theorem iicDom_left_inv (d : PDec σ α) (e : Set.Iic d) :
    PDec.of (restrict d.run (Subtype.val '' {x : dom d.run | x.1 ∈ dom e.1.run})) = e.1 := by
  have : Subtype.val '' {x : dom d.run | x.1 ∈ dom e.1.run} = dom e.1.run := by
    ext s
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hs
      exact ⟨⟨s, dom_mono e.2 hs⟩, hs, rfl⟩
  rw [this]
  exact restrict_dom_of_extends e.2

theorem iicDom_right_inv (d : PDec σ α) (S : Set (dom d.run)) :
    {x : dom d.run | x.1 ∈ dom (restrict d.run (Subtype.val '' S))} = S := by
  ext ⟨x, hx⟩
  show (restrict d.run (Subtype.val '' S) x).isSome ↔ _
  unfold restrict
  by_cases hS : x ∈ Subtype.val '' S
  · rw [ite_eq_left hS]
    obtain ⟨y, hy, rfl⟩ := hS
    exact ⟨fun _ => hy, fun _ => hx⟩
  · rw [ite_eq_right hS]
    exact ⟨fun h => (by cases h), fun h => absurd ⟨⟨x, hx⟩, h, rfl⟩ hS⟩

theorem iicDom_le_iff (d : PDec σ α) (e f : Set.Iic d) :
    {x : dom d.run | x.1 ∈ dom e.1.run} ≤ {x : dom d.run | x.1 ∈ dom f.1.run} ↔ e ≤ f := by
  constructor
  · intro h s a hs
    have hes : s ∈ dom e.1.run := by show (e.1.run s).isSome; rw [hs]; rfl
    have hf : s ∈ dom f.1.run := h (a := ⟨s, dom_mono e.2 hes⟩) hes
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hf
    have h1 := e.2 s a hs
    have h2 := f.2 s b hb
    rw [h1] at h2
    cases h2
    exact hb
  · intro h x hx
    exact dom_mono h hx

/-! ## Joins, conflicts and maximality -/

theorem compatible_of_le {d e u : PDec σ α} (hd : d ≤ u) (he : e ≤ u) :
    Compatible d.run e.run := by
  intro s a b ha hb
  exact Option.some.inj ((hd s a ha).symm.trans (he s b hb))

theorem orElse_isLUB {d e : PDec σ α} (h : Compatible d.run e.run) :
    IsLUB {d, e} (PDec.of (orElse d.run e.run)) := by
  refine ⟨?_, ?_⟩
  · rintro x (rfl | rfl)
    · intro s a hs
      simp [PDec.run_of, orElse, hs]
    · intro s b hs
      show orElse d.run x.run s = some b
      simp only [orElse]
      cases hd : d.run s with
      | none => exact hs
      | some a => rw [h s a b hd hs]
  · intro u hu s c hs
    have hd : d ≤ u := hu (Or.inl rfl)
    have he : e ≤ u := hu (Or.inr rfl)
    simp only [PDec.run_of, orElse] at hs
    cases hds : d.run s with
    | some a =>
      rw [hds] at hs
      cases hs
      exact hd s _ hds
    | none =>
      rw [hds] at hs
      exact he s c hs

theorem meet_isGLB [DecidableEq α] {d e : PDec σ α} :
    IsGLB {d, e} (PDec.of (meet d.run e.run)) := by
  refine ⟨?_, ?_⟩
  · rintro x (rfl | rfl) <;> intro s a hs <;>
      simp only [PDec.run_of, meet] at hs <;> split at hs
    · exact hs
    · cases hs
    · next h => rw [← h]; exact hs
    · cases hs
  · intro u hu s a hs
    have hd : u ≤ d := hu (Or.inl rfl)
    have he : u ≤ e := hu (Or.inr rfl)
    have h1 := hd s a hs
    have h2 := he s a hs
    show (if d.run s = e.run s then d.run s else none) = some a
    rw [ite_eq_left (h1.trans h2.symm)]
    exact h1

theorem not_exists_ub_of_conflict {d e : PDec σ α} {s : σ} {a b : α}
    (ha : d.run s = some a) (hb : e.run s = some b) (hab : a ≠ b) :
    ¬ ∃ u : PDec σ α, d ≤ u ∧ e ≤ u := by
  rintro ⟨u, hd, he⟩
  exact hab (compatible_of_le hd he s a b ha hb)

theorem isMax_of_isTotal {d : PDec σ α} (h : IsTotal d.run) : IsMax d := by
  intro e hde s a hs
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h s)
  rw [hde s b hb] at hs
  cases hs
  exact hb

theorem isTotal_of_isMax [Nonempty α] {d : PDec σ α} (h : IsMax d) : IsTotal d.run := by
  classical
  intro s
  cases hs : d.run s with
  | some a => rfl
  | none =>
    let a : α := Classical.arbitrary α
    let e : PDec σ α := PDec.of fun t => if t = s then some a else d.run t
    have hde : d ≤ e := by
      intro t b ht
      show (if t = s then some a else d.run t) = some b
      rw [ite_eq_right (by rintro rfl; rw [hs] at ht; cases ht)]
      exact ht
    have := h hde s a (by show (if s = s then some a else d.run s) = some a; simp)
    rw [hs] at this
    cases this

theorem not_exists_top {s : σ} {a b : α} (hab : a ≠ b) :
    ¬ ∃ u : PDec σ α, ∀ d, d ≤ u := by
  rintro ⟨u, hu⟩
  exact not_exists_ub_of_conflict (d := PDec.of fun _ => some a)
    (e := PDec.of fun _ => some b) (s := s) rfl rfl hab ⟨u, hu _, hu _⟩

end Silmaril.Proofs.Formats.TextDecoder
