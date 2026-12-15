module

public import Silmaril.SSA.SSANesting.Typed.Defs

/-! Typed instances of Neel Krishnaswami's §3.6. -/

public section

namespace SSA.Ord.Iface.Proofs

open Flow

variable {S : Sig} {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop}
  {D : P.KLab keep → Option (P.KLab keep)}

/-- All globally typed names resolve before any blocks are removed. -/
theorem flow_consistent (P : Iface S Γ L) : P.flow.Consistent := by
  constructor
  · rintro n ⟨A, v⟩ _
    cases v with
    | inp x => exact .inl ⟨x, rfl⟩
    | param i => exact .inr ⟨some ⟨A, i⟩, .inr ⟨.z, rfl⟩⟩
    | bnd p x => exact .inr ⟨p, .inl ⟨x, rfl⟩⟩
  · rintro n ⟨A, y⟩ _
    cases y with
    | exit i => exact .inl ⟨i, rfl⟩
    | blk i => exact .inr ⟨⟨A, i⟩, rfl⟩

/-- (N1) The typed judgement enforces both local freshness and (N). -/
theorem nesting_of_derives (h : P.Derives keep D) :
    (P.flowOn keep).UseFresh ∧ (P.flowOn keep).Nesting := by
  exact nesting_of_isDer (Iface.derives_iff.mp h)

/-- (N2) These hypotheses construct a typed witness on the canonical tree. -/
theorem derives_nestingTree (hf : (P.flowOn keep).UseFresh) (h : (P.flowOn keep).Nesting)
    (hr : ∀ b, (P.flowOn keep).Reach (some b)) :
    P.Derives keep (P.flowOn keep).nestingTree := by
  exact ⟨nestingTree_rooted h.entry hr, ⟨P.nestingDer hf h hr⟩⟩

/-- (N1)–(N3) No derivation or acyclicity witness is needed for the test. -/
theorem derives_iff_live (hr : ∀ b, (P.flowOn keep).Reach (some b)) :
    (∃ D, P.Derives keep D) ↔ (P.flowOn keep).UseFresh ∧
      (P.flowOn keep).live none ⊆ (P.flowOn keep).inp ∧ (P.flowOn keep).Consistent := by
  constructor
  · rintro ⟨D, hd⟩
    obtain ⟨hf, h⟩ := nesting_of_derives hd
    exact ⟨hf, h.entry, h.consistent⟩
  · rintro ⟨hf, h⟩
    exact ⟨_, derives_nestingTree hf ((nesting_iff hr).mpr h) hr⟩

/-- (N3) The test for the full flat interface has no resolution premise. -/
theorem derives_all_iff_live (hr : ∀ b, P.flow.Reach (some b)) :
    (∃ D, P.Derives (fun _ => True) D) ↔ P.flow.UseFresh ∧ P.flow.live none ⊆ P.flow.inp := by
  let keep : Lab P.N → Prop := fun _ => True
  have ha : ∀ b, P.flow.Reach (some b) ↔ ∃ i : P.KLab keep, i.val = b :=
    fun b => ⟨fun _ => ⟨⟨b, trivial⟩, rfl⟩, fun _ => hr b⟩
  constructor
  · rintro ⟨D, hd⟩
    obtain ⟨hf, h⟩ := nesting_of_derives hd
    refine ⟨?_, ?_⟩
    · rintro (_ | b)
      · exact hf none
      · exact hf (some ⟨b, trivial⟩)
    · have he := h.entry
      change (P.flow.comap Subtype.val Subtype.val_injective).live none ⊆ P.flow.inp at he
      rw [live_comap ha] at he
      exact he
  · rintro ⟨hf, h⟩
    obtain ⟨hf', h'⟩ := nesting_comap (hι := Subtype.val_injective) ha hf h (flow_consistent P)
    exact ⟨_, derives_nestingTree hf' h' (reach_comap ha)⟩

/-- (N2′) A typed derivation on the reachable labels, without a derivation on the full table. -/
theorem derives_reachable_nestingTree (hf : P.flow.UseFresh) (h : P.flow.live none ⊆ P.flow.inp) :
    P.flow.reachableFlow.Nesting ∧
      P.Derives (fun b => P.flow.Reach (some b)) P.flow.reachableFlow.nestingTree := by
  have hr : ∀ b, P.flow.Reach (some b) ↔ ∃ i : {b // P.flow.Reach (some b)}, i.val = b :=
    fun b => ⟨fun hb => ⟨⟨b, hb⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.property⟩
  obtain ⟨hf', h'⟩ := nesting_comap (hι := Subtype.val_injective) hr hf h (flow_consistent P)
  exact ⟨h', derives_nestingTree hf' h' (reach_comap hr)⟩

/-- (N4) Both canonical trees support the typed judgement. -/
theorem canonical_typed_derivations (hf : (P.flowOn keep).UseFresh) (h : (P.flowOn keep).Nesting)
    (hr : ∀ b, (P.flowOn keep).Reach (some b)) :
    P.Derives keep (P.flowOn keep).nestingTree ∧
      ∃ T, P.Derives keep T ∧ ∀ b, (P.flowOn keep).IsIdom (T b) b := by
  have hd := derives_nestingTree hf h hr
  obtain ⟨T, hT, hd'⟩ := hd.exists_domTree hr
  exact ⟨hd, T, hd', hT⟩

end SSA.Ord.Iface.Proofs
