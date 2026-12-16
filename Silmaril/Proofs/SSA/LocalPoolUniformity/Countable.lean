module

public import Silmaril.Proofs.SSA.LocalPoolUniformity.Replacement

/-! Restrict each observation to a countable witness, as in PoolTraces.Uniformity. -/

@[expose] public section

namespace SSA.LocalPoolUniformity.Proofs

open SSA Nom SepAlg SSA.Pool Pool.PoolTraces.Uniformity
open scoped Pointwise ProdAlg

variable {α : Type} {S : Sys α} {u v : α}

def within (S : Sys α) (P : Set α) : Sys α where
  step u v := S.step u v ∧ u ∈ P ∧ v ∈ P
  move u b v := S.move u b v ∧ u ∈ P ∧ v ∈ P
  bot := S.bot

private theorem limitedReach (h : S.Reach u v) :
    ∃ P : Set α, P.Countable ∧ u ∈ P ∧ v ∈ P ∧ ∀ Q, P ⊆ Q → (within S Q).Reach u v := by
  induction h with
  | refl =>
    exact ⟨{u}, Set.countable_singleton _, rfl, rfl, fun _ _ => .refl _⟩
  | @tail v w _ h ih =>
    obtain ⟨P, hc, hu, hv, hr⟩ := ih
    refine ⟨P ∪ {w}, hc.union (Set.countable_singleton _), .inl hu, .inr rfl, fun Q hs => ?_⟩
    refine (hr Q (Set.subset_union_left.trans hs)).trans ?_
    rcases h with h | ⟨b, h⟩
    · exact .step ⟨h, hs (.inl hv), hs (.inr rfl)⟩
    · exact .move (b := b) ⟨h, hs (.inl hv), hs (.inr rfl)⟩

private theorem limitedDiv (h : S.Div u) :
    ∃ P : Set α, P.Countable ∧ ∀ Q, P ⊆ Q → (within S Q).Div u := by
  let I := {x // S.Div x}
  have next (x : I) : ∃ y : I, S.bot x.val ∨ S.step x.val y.val := by
    rcases x.property.unfold with hb | ⟨t, hs, ht⟩
    · exact ⟨x, .inl hb⟩
    · exact ⟨⟨t, ht⟩, .inr hs⟩
  choose f hf using next
  let xs : ℕ → I := Nat.rec ⟨u, h⟩ fun _ x => f x
  let P := Set.range fun n => (xs n).val
  refine ⟨P, Set.countable_range _, fun Q hQ => ⟨fun x => x ∈ P, ⟨0, rfl⟩, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  rcases hf (xs n) with hb | hs
  · exact .inl hb
  · exact .inr ⟨(xs (n + 1)).val, ⟨hs, hQ ⟨n, rfl⟩, hQ ⟨n + 1, rfl⟩⟩, n + 1, rfl⟩

private theorem limitedInf (h : S.Inf u) :
    ∃ P : Set α, P.Countable ∧ ∀ Q, P ⊆ Q → (within S Q).Inf u := by
  let I := {x // S.Inf x}
  have next (x : I) : ∃ (y : I) (v : α) (P : Set α), P.Countable ∧
      ∀ Q, P ⊆ Q → (within S Q).Reach x.val v ∧ (within S Q).move v true y.val := by
    obtain ⟨v, w, hr, hm, hi⟩ := x.property.unfold
    obtain ⟨P, hc, _, hv, hp⟩ := limitedReach hr
    exact ⟨⟨w, hi⟩, v, P ∪ {w}, hc.union (Set.countable_singleton _), fun Q h =>
      ⟨hp Q (Set.subset_union_left.trans h), hm, h (.inl hv), h (.inr rfl)⟩⟩
  choose f v P hc hR using next
  let xs : ℕ → I := Nat.rec ⟨u, h⟩ fun _ x => f x
  refine ⟨⋃ n, P (xs n), Set.countable_iUnion (fun n => hc (xs n)), fun Q hQ =>
    ⟨fun x => x ∈ Set.range (fun n => (xs n).val), ⟨0, rfl⟩, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  obtain ⟨hr, hm⟩ := hR (xs n) Q (fun _ hx => hQ (Set.mem_iUnion.2 ⟨n, hx⟩))
  exact ⟨_, _, hr, hm, n + 1, rfl⟩

variable {m : Mode} {E : Test} {s t : St E}

/-- Pick at most one rank for each state and integer key. -/
private def occurs (s : St E) (k : ℤ) (r : Rank) : Prop :=
  ∃ z i, FitsAt sem s.2.1 (E.part s.2.2) z ∧ z.1.val.1.val k = some ⟨(i, .inl r)⟩

private theorem boundedSet {P : Set (St E)} (hP : P.Countable) : ∃ r, P ⊆ {s | Bounded r s} := by
  classical
  have pick (s : St E) (k : ℤ) : ∃ r, ∀ b, occurs s k b → b = r := by
    by_cases h : ∃ b, occurs s k b
    · obtain ⟨b, z, i, hz, hb⟩ := h
      refine ⟨b, ?_⟩
      rintro _ ⟨z', _, hz', hb'⟩
      obtain rfl := hz.unique hz'
      exact Sum.inl.inj (Prod.mk.inj (Excl.mk.inj (Option.some.inj (hb'.symm.trans hb)))).2
    · exact ⟨.leaf, fun _ hb => (h ⟨_, hb⟩).elim⟩
  choose b hb using pick
  let : Countable P := hP.to_subtype
  let R := Set.range (fun p : P × ℤ => b p.1 p.2)
  have hc : (R ∪ {Rank.leaf}).Countable := (Set.countable_range _).union (Set.countable_singleton _)
  obtain ⟨f, hf⟩ := hc.exists_eq_range ⟨.leaf, .inr rfl⟩
  refine ⟨.branch f, fun s hs z hz k i r hr => ?_⟩
  have h : r ∈ R ∪ {Rank.leaf} := .inl ⟨(⟨s, hs⟩, k), (hb s k r ⟨z, i, hz, hr⟩).symm⟩
  rw [hf] at h
  exact h

noncomputable def limited (m : Mode) (E : Test) (r : Rank) : Sys (St E) :=
  within (sys (engine m) sem E) {s | Bounded r s}

theorem boundReach (hr : (sys (engine m) sem E).Reach s t) :
    ∃ r, (limited m E r).Reach s t := by
  obtain ⟨_, hc, _, _, h⟩ := limitedReach hr
  obtain ⟨r, hp⟩ := boundedSet hc
  exact ⟨r, h _ hp⟩

theorem boundDiv (hr : (sys (engine m) sem E).Reach s t) (hd : (sys (engine m) sem E).Div t) :
    ∃ r, (limited m E r).Reach s t ∧ (limited m E r).Div t := by
  obtain ⟨_, hc, _, _, h⟩ := limitedReach hr
  obtain ⟨_, hc', h'⟩ := limitedDiv hd
  obtain ⟨r, hp⟩ := boundedSet (hc.union hc')
  exact ⟨r, h _ (Set.subset_union_left.trans hp), h' _ (Set.subset_union_right.trans hp)⟩

theorem boundInf (hi : (sys (engine m) sem E).Inf s) : ∃ r, (limited m E r).Inf s := by
  obtain ⟨_, hc, h⟩ := limitedInf hi
  obtain ⟨r, hp⟩ := boundedSet hc
  exact ⟨r, h _ hp⟩

end SSA.LocalPoolUniformity.Proofs
