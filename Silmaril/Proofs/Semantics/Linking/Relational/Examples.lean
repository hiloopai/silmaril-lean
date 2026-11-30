module

import Silmaril.Semantics.Linking.Relational.Thms

/-! Checked examples of heterogeneous linking and the limits of the collection laws. -/

namespace Silmaril.Semantics.Linking.Relational.Examples

private def compatiblePorts : LinkRel Bool Nat Bool :=
  {p | p.1.1 = p.2 ∧ p.1.2 = 2}

private def combinedFootprint : LinkRel Nat Nat Nat :=
  (fun p : Nat × Nat => p.1 + p.2).graph

private abbrev ObjectLink := LinkRel (Bool × Nat) (Nat × Nat) (Bool × Nat)

private def observedLink (objects : ObjectLink) : ObjectLink :=
  objects ⊓ comap compatiblePorts Prod.fst Prod.fst Prod.fst ⊓
    comap combinedFootprint Prod.snd Prod.snd Prod.snd

/-- Object admissibility, ports and footprints each constrain the same triple. -/
private theorem independent_observations :
    (((true, 3), (2, 4)), (true, 7)) ∈ observedLink ⊤ ∧
      (((true, 3), (2, 4)), (true, 7)) ∉ observedLink ⊥ ∧
      (((true, 3), (2, 4)), (true, 8)) ∉ observedLink ⊤ ∧
      (((true, 3), (2, 4)), (false, 7)) ∉ observedLink ⊤ := by
  refine ⟨⟨⟨Set.mem_univ _, rfl, rfl⟩, rfl⟩, ?_, ?_, ?_⟩
  · exact fun h => h.1.1
  · rintro ⟨_, h⟩
    exact (by decide : 3 + 4 ≠ 8) h
  · rintro ⟨⟨_, h, _⟩, _⟩
    exact (by decide : true ≠ false) h

private def countEnabled : LinkRel Bool Nat Nat :=
  (fun p : Bool × Nat => p.2 + if p.1 then 1 else 0).graph

private theorem heterogeneous_fold : 6 ∈ foldFrom countEnabled 4 [true, false, true] :=
  ⟨5, ⟨5, ⟨4, rfl, rfl⟩, rfl⟩, rfl⟩

private def graph {A : Type} (f : A → A → A) : BinaryLink A :=
  (fun p : A × A => f p.1 p.2).graph

private theorem graph_assoc {A : Type} (f : A → A → A)
    (assoc : ∀ a b c, f (f a b) c = f a (f b c)) : Associative (graph f) := by
  intro a b c out
  change (∃ ab, f a b = ab ∧ f ab c = out) ↔ (∃ bc, f b c = bc ∧ f a bc = out)
  simp [← assoc]

private theorem graph_comm {A : Type} (f : A → A → A)
    (comm : ∀ a b, f a b = f b a) : Commutative (graph f) := by
  intro a b out
  change f a b = out ↔ f b a = out
  rw [comm a b]

/-- Natural addition descends to multisets and distinguishes repeated inputs. -/
private theorem addition_retains_multiplicity :
    ({n | n ∈ ([2, 3] : List Nat)}, 7) ∈ supportLink (graph Nat.add) ∧
    ((↑([2, 3] : List Nat) : Multiset Nat), 7) ∉ multisetLink (graph Nat.add) := by
  constructor
  · apply (supportLink_iff _ _).mpr
    refine ⟨[2, 2, 3], ?_, ⟨5, ⟨3, rfl, rfl⟩, rfl⟩⟩
    ext n
    simp
  · intro h
    have hList := (multisetLink_coe_iff (graph_assoc _ Nat.add_assoc)
      (graph_comm _ Nat.add_comm) [2, 3] 7).mp h
    have impossible : ((2, 3), 7) ∉ graph Nat.add := by
      change ¬ (2 + 3 = 7)
      decide
    exact impossible ((listFold_pair _ _ _).mp hList)

/-- Even a coherent support linker tests exact support, so inclusion of input
sets need not preserve a given outcome. -/
private theorem max_support_comparison :
    ({n | n ∈ ([2, 3, 2] : List Nat)}, 3) ∈ supportLink (graph Nat.max) ∧
    ({n | n ∈ ([2, 3, 2, 4] : List Nat)}, 3) ∉ supportLink (graph Nat.max) := by
  have assoc := graph_assoc Nat.max Nat.max_assoc
  have comm := graph_comm Nat.max Nat.max_comm
  have idem : Idempotent (graph Nat.max) := by
    intro a out
    change max a a = out ↔ out = a
    rw [max_self, eq_comm]
  refine ⟨(supportLink_setOf_iff assoc comm idem _ _).mpr ⟨3, ⟨2, rfl, rfl⟩, rfl⟩, ?_⟩
  intro h
  obtain ⟨tail, ⟨inner, ⟨last, rfl, hlast⟩, hinner⟩, htail⟩ :=
    (supportLink_setOf_iff assoc comm idem _ _).mp h
  change Nat.max 2 4 = inner at hlast
  subst inner
  change Nat.max 3 4 = tail at hinner
  subst tail
  exact (by decide : Nat.max 2 4 ≠ 3) htail

private def constantFalse : BinaryLink Bool := graph fun _ _ => false
private def xorLink : BinaryLink Bool := graph Bool.xor

private theorem join_loses_associativity :
    Associative constantFalse ∧ Associative xorLink ∧ ¬ Associative (constantFalse ⊔ xorLink) := by
  refine ⟨graph_assoc _ (by intros; rfl), graph_assoc _ (by decide), ?_⟩
  intro assoc
  have left : ∃ mid, ((false, true), mid) ∈ constantFalse ⊔ xorLink ∧
      ((mid, true), true) ∈ constantFalse ⊔ xorLink := ⟨false, Or.inl rfl, Or.inr rfl⟩
  obtain ⟨mid, hmid, htrue⟩ := (assoc false true true true).mp left
  cases mid with
  | false =>
    change false = true ∨ Bool.xor false false = true at htrue
    exact (by decide : ¬ (false = true ∨ Bool.xor false false = true)) htrue
  | true =>
    change false = true ∨ Bool.xor true true = true at hmid
    exact (by decide : ¬ (false = true ∨ Bool.xor true true = true)) hmid

/-- Each graph is single-valued. Their join admits two different outputs at one pair. -/
private theorem join_loses_single_valuedness :
    ∃ inp out₁ out₂, out₁ ≠ out₂ ∧ (inp, out₁) ∈ constantFalse ⊔ xorLink ∧
      (inp, out₂) ∈ constantFalse ⊔ xorLink :=
  ⟨(false, true), false, true, by decide, Or.inl rfl, Or.inr rfl⟩

end Silmaril.Semantics.Linking.Relational.Examples
