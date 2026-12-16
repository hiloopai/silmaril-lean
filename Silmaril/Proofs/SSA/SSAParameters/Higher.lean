module

public import Silmaril.SSA.SSAParameters.Higher.Defs

/-! Identify lexical layout with dom and derive nesting-dominance for function references. -/

public section

namespace SSA.Parameters.Higher.Proofs

open SSA.Ord

variable {B C : Type} (P : Program B C) {D : B → Option B}
  {r p n x : Option B} {path : List (Option B)}

theorem live_iff :
    x ∈ P.flow.live n ↔
      (.inl x ∈ P.names n ∨ ∃ b, .inr b ∈ P.names n ∧ x ∈ P.flow.live (some b)) ∧ x ≠ n := by
  constructor
  · intro h
    cases h with
    | here hx hne => exact ⟨.inl hx.1, hne⟩
    | back he hx hne => exact ⟨.inr ⟨_, he, hx⟩, hne⟩
  · rintro ⟨h | ⟨b, he, hx⟩, hne⟩
    · exact .here ⟨h, hne⟩ hne
    · exact .back he hx hne

theorem layout_iff : P.Layout D ↔ P.flow.IsDer D := by
  constructor
  · intro h
    refine ⟨h.rooted, ?_, ?_⟩
    · rintro n x ⟨hx, hne⟩
      exact .inr ⟨x, (h.param n x hx).resolve_left hne, rfl⟩
    · intro n b hb
      exact .inr ⟨b, rfl, h.label n b hb⟩
  · intro h
    refine ⟨h.rooted, ?_, ?_⟩
    · intro n x hx
      by_cases eq : x = n
      · exact .inl eq
      rcases h.scope n ⟨hx, eq⟩ with hf | ⟨y, hy, hxy⟩
      · exact hf.elim
      · exact .inr ((show x = y from hxy).symm ▸ hy)
    · intro n b hb
      rcases h.jump n hb with hf | ⟨c, eq, hc⟩
      · exact hf.elim
      · exact (show c = b from eq) ▸ hc

theorem layout_closed (h : P.Layout D) : P.flow.live none = ∅ :=
  Set.Subset.antisymm (Flow.nesting_of_isDer ((layout_iff P).mp h)).2.entry (Set.empty_subset _)

theorem closed_layout (hr : ∀ b, P.flow.Reach (some b)) (h : P.flow.live none = ∅) :
    P.Layout P.flow.nestingTree := by
  have hf : P.flow.UseFresh := fun _ _ hx => hx.2
  have hc : P.flow.Consistent := ⟨fun _ x _ => .inr ⟨x, rfl⟩, fun _ b _ => .inr ⟨b, rfl⟩⟩
  have hn : P.flow.Nesting := (Flow.nesting_iff hr).mpr ⟨by rw [h]; exact Set.empty_subset _, hc⟩
  exact (layout_iff P).mpr (Flow.nestingTree_isDer hf hn hr)

theorem wellFormed_of_layout (h : P.Layout D) : P.WellFormed := by
  rintro a b (eq | hab) (eq' | hba)
  · exact eq
  · exact eq
  · exact eq'.symm
  · exact ((Flow.nesting_of_isDer ((layout_iff P).mp h)).2.irrefl a (hab.trans hba)).elim

theorem nesting_path (noBack : P.encloses p r → r = p) (hp : P.encloses p n)
    (hl : P.flow.Path r n path) : p ∈ path := by
  rcases hp with rfl | hp
  · exact hl.end_mem
  by_contra h
  have hn := Flow.nests_path hl hp (fun hx => h (List.mem_of_mem_tail hx))
  exact h ((noBack (.inr hn)) ▸ hl.start_mem)

end SSA.Parameters.Higher.Proofs
