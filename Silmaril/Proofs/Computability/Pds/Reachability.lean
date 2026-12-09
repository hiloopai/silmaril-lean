module

public import Silmaril.Computability.Pds.Defs

public section

namespace Silmaril.Proofs.Computability.Pds

open Silmaril.Computability.Pds

universe u v

variable {P : Type u} {Γ : Type v}

/-! ## Inverting reachability -/

theorem reaches_iff {s : System P Γ} {tgt : Config P Γ → Prop} {c : Config P Γ} :
    s.Reaches tgt c ↔
      tgt c ∨ ∃ r ∈ s.rules, r.source = c.location ∧ ∃ rest,
        c.stack = r.pop :: rest ∧
          ∀ t ∈ r.targets, s.Reaches tgt ⟨t.location, t.push ++ rest⟩ := by
  constructor
  · intro h
    cases h with
    | leaf h => exact Or.inl h
    | rule r hr hsource rest hstack hsucc =>
      exact Or.inr ⟨r, hr, hsource, rest, hstack, hsucc⟩
  · rintro (h | ⟨r, hr, hsource, rest, hstack, hsucc⟩)
    · exact .leaf h
    · exact .rule r hr hsource rest hstack hsucc

theorem reaches_mono {s : System P Γ} {p q : Config P Γ → Prop}
    (hpq : ∀ c, p c → q c) {c : Config P Γ} (h : s.Reaches p c) : s.Reaches q c := by
  induction h with
  | leaf h => exact .leaf (hpq _ h)
  | rule r hr hsource rest hstack _ ih => exact .rule r hr hsource rest hstack ih

/-! ## The vacuous branch and dead ends -/

/-- A rule with no targets reaches outright: its obligation is empty. This is the rule
`⟨p, γ⟩ ↪ ∅` of the literature, and it is the only vacuous reachability in the model. -/
theorem reaches_of_targets_nil {s : System P Γ} {tgt : Config P Γ → Prop}
    {c : Config P Γ} {r : Rule P Γ} (hr : r ∈ s.rules) (hsource : r.source = c.location)
    (rest : List Γ) (hstack : c.stack = r.pop :: rest) (hnil : r.targets = []) :
    s.Reaches tgt c :=
  .rule r hr hsource rest hstack (by simp [hnil])

/-- A dead end reaches nothing: a configuration outside the target set at which no rule is
enabled. -/
theorem not_reaches_of_deadEnd {s : System P Γ} {tgt : Config P Γ → Prop}
    {c : Config P Γ} (hc : ¬ tgt c)
    (hrule : ∀ r ∈ s.rules, r.source = c.location → ∀ rest, c.stack ≠ r.pop :: rest) :
    ¬ s.Reaches tgt c := by
  intro h
  rcases reaches_iff.1 h with htgt | ⟨r, hr, hsource, rest, hstack, -⟩
  · exact hc htgt
  · exact hrule r hr hsource rest hstack

/-- **Nothing can be done on an empty stack.** Every rule pops a symbol, so a configuration
with an empty stack reaches the target set exactly when it is already in it. This is why the
reduction puts the automaton's empty universal groups — which apply to the empty stack too —
into the *target set* rather than into a rule. -/
theorem reaches_iff_target_of_stack_nil {s : System P Γ} {tgt : Config P Γ → Prop}
    {c : Config P Γ} (h : c.stack = []) : s.Reaches tgt c ↔ tgt c := by
  refine ⟨fun hr => ?_, System.Reaches.leaf⟩
  rcases reaches_iff.1 hr with htgt | ⟨r, -, -, rest, hstack, -⟩
  · exact htgt
  · rw [h] at hstack
    exact absurd hstack (by simp)

/-- A rule one of whose targets reaches nothing is useless: the rule is not vacuously
satisfied. -/
theorem not_usable_of_target_stuck {s : System P Γ} {tgt : Config P Γ → Prop}
    {r : Rule P Γ} {t : Target P Γ} (ht : t ∈ r.targets)
    {rest : List Γ} (hstuck : ¬ s.Reaches tgt ⟨t.location, t.push ++ rest⟩) :
    ¬ ∀ t' ∈ r.targets, s.Reaches tgt ⟨t'.location, t'.push ++ rest⟩ := by
  intro h
  exact hstuck (h t ht)

/-! ## The locations and stack symbols a run can use -/

theorem location_mem_locations {s : System P Γ} {r : Rule P Γ} (hr : r ∈ s.rules) :
    r.source ∈ s.locations ∧ ∀ t ∈ r.targets, t.location ∈ s.locations := by
  refine ⟨List.mem_flatMap.2 ⟨r, hr, by simp⟩, fun t ht => ?_⟩
  exact List.mem_flatMap.2 ⟨r, hr, by simp [List.mem_map]; exact Or.inr ⟨t, ht, rfl⟩⟩

theorem pop_mem_stackSymbols {s : System P Γ} {r : Rule P Γ} (hr : r ∈ s.rules) :
    r.pop ∈ s.stackSymbols :=
  List.mem_flatMap.2 ⟨r, hr, by simp⟩

end Silmaril.Proofs.Computability.Pds
