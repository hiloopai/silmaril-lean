module

public import Silmaril.Semantics.StrictOrderExtension.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.WellFounded
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Preorder.Finite

/-!
# Extending a strict order by one pair: proofs
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.StrictOrderExtension

open Silmaril.Semantics.StrictOrderExtension

universe u

variable {α : Type u} {r : α → α → Prop} {a b x y : α}

theorem addPair_mono {s : α → α → Prop} (h : ∀ x y, r x y → s x y) :
    addPair r a b x y → addPair s a b x y := by
  rintro (hxy | ⟨hxa, hby⟩)
  · exact Or.inl (h _ _ hxy)
  · exact Or.inr ⟨hxa.imp_right (h _ _), hby.imp_right (h _ _)⟩

theorem addPair_trans (htr : ∀ {x y z}, r x y → r y z → r x z) {z : α} :
    addPair r a b x y → addPair r a b y z → addPair r a b x z := by
  rintro (hxy | ⟨hxa, hby⟩) (hyz | ⟨hya, hbz⟩)
  · exact Or.inl (htr hxy hyz)
  · refine Or.inr ⟨Or.inr ?_, hbz⟩
    rcases hya with rfl | hya
    · exact hxy
    · exact htr hxy hya
  · refine Or.inr ⟨hxa, Or.inr ?_⟩
    rcases hby with rfl | hby
    · exact hyz
    · exact htr hby hyz
  · exact Or.inr ⟨hxa, hbz⟩

theorem addPair_irrefl (hirr : ∀ x, ¬ r x x) (htr : ∀ {x y z}, r x y → r y z → r x z)
    (hba : ¬ (b = a ∨ r b a)) (x : α) : ¬ addPair r a b x x := by
  rintro (hxx | ⟨hxa, hbx⟩)
  · exact hirr x hxx
  · apply hba
    rcases hbx with rfl | hbx
    · exact hxa
    · rcases hxa with rfl | hxa
      · exact Or.inr hbx
      · exact Or.inr (htr hbx hxa)

theorem transGen_iff_addPair (htr : ∀ {x y z}, r x y → r y z → r x z) :
    Relation.TransGen (fun x y => r x y ∨ (x = a ∧ y = b)) x y ↔ addPair r a b x y := by
  constructor
  · intro h
    induction h with
    | single h =>
      rcases h with h | ⟨rfl, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
    | tail _ h ih =>
      refine addPair_trans (r := r) (a := a) (b := b) htr ih ?_
      rcases h with h | ⟨rfl, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
  · rintro (h | ⟨hxa, hby⟩)
    · exact .single (Or.inl h)
    · have hab : Relation.TransGen (fun x y => r x y ∨ (x = a ∧ y = b)) a b :=
        .single (Or.inr ⟨rfl, rfl⟩)
      have hxb : Relation.TransGen (fun x y => r x y ∨ (x = a ∧ y = b)) x b := by
        rcases hxa with rfl | hxa
        · exact hab
        · exact .head (Or.inl hxa) hab
      rcases hby with rfl | hby
      · exact hxb
      · exact .tail hxb (Or.inl hby)

theorem addPair_iff_of_rel (htr : ∀ {x y z}, r x y → r y z → r x z)
    (hx : (x = a ∨ r x a) → r x b) : addPair r a b x y ↔ r x y := by
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨hxa, hby⟩)
  · exact h
  · rcases hby with rfl | hby
    · exact hx hxa
    · exact htr (hx hxa) hby

theorem exists_maximal_of_finite (hirr : ∀ x, ¬ r x x)
    (htr : ∀ {x y z}, r x y → r y z → r x z) {S : Set α} (hS : S.Finite)
    (hne : S.Nonempty) : ∃ m ∈ S, ∀ x ∈ S, ¬ r m x := by
  have : Finite S := hS.to_subtype
  let r' : S → S → Prop := fun x y => r y.1 x.1
  have : IsTrans S r' := ⟨fun _ _ _ h₁ h₂ => htr h₂ h₁⟩
  have : Std.Irrefl r' := ⟨fun x => hirr x.1⟩
  have hwf : WellFounded r' := Finite.wellFounded_of_trans_of_irrefl r'
  obtain ⟨m, -, hm⟩ := hwf.has_min Set.univ ⟨⟨hne.some, hne.some_mem⟩, trivial⟩
  exact ⟨m.1, m.2, fun x hx h => hm ⟨x, hx⟩ trivial h⟩

theorem exists_total_extension [Finite α] (Good : (α → α → Prop) → Prop)
    (step : ∀ r, Good r → ∀ a b, a ≠ b → ¬ r a b → ¬ r b a →
      ∃ r', Good r' ∧ (∀ x y, r x y → r' x y) ∧ (r' a b ∨ r' b a))
    (r : α → α → Prop) (hr : Good r) :
    ∃ r', Good r' ∧ (∀ x y, r x y → r' x y) ∧ Total r' := by
  classical
  let inc : (α → α → Prop) → Set (α × α) :=
    fun r => {p | p.1 ≠ p.2 ∧ ¬ r p.1 p.2 ∧ ¬ r p.2 p.1}
  suffices h : ∀ n, ∀ r, Good r → (inc r).ncard = n →
      ∃ r', Good r' ∧ (∀ x y, r x y → r' x y) ∧ Total r' from h _ r hr rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r hr hn
    by_cases htot : Total r
    · exact ⟨r, hr, fun _ _ h => h, htot⟩
    · obtain ⟨a, b, hab, hn'⟩ : ∃ a b, a ≠ b ∧ ¬ (r a b ∨ r b a) := by
        simpa [Total] using htot
      have hrab : ¬ r a b := fun h => hn' (Or.inl h)
      have hrba : ¬ r b a := fun h => hn' (Or.inr h)
      obtain ⟨r', hr', hsub, hab'⟩ := step r hr a b hab hrab hrba
      have hlt : (inc r').ncard < n := by
        rw [← hn]
        refine Set.ncard_lt_ncard ⟨fun p hp => ?_, fun h => ?_⟩ (Set.toFinite _)
        · exact ⟨hp.1, fun h => hp.2.1 (hsub _ _ h), fun h => hp.2.2 (hsub _ _ h)⟩
        · have hmem : (a, b) ∈ inc r' := h ⟨hab, hrab, hrba⟩
          rcases hab' with h' | h'
          · exact hmem.2.1 h'
          · exact hmem.2.2 h'
      obtain ⟨r'', hr'', hsub', htot''⟩ := ih _ hlt r' hr' rfl
      exact ⟨r'', hr'', fun x y h => hsub' _ _ (hsub _ _ h), htot''⟩

end Silmaril.Proofs.Semantics.StrictOrderExtension
