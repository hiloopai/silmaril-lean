module

public import Silmaril.Jitawa.Heap.Defs

/-!
# Proofs: ordered-map diffs

Proofs for the ordered-map part of `Silmaril.Jitawa.Heap.Thms`: on sorted maps the merge
`OrdMap.diff` yields exactly the entries `OrdMap.entryAt` assigns to keys. Nothing imports this
module except that header.
-/

public section

namespace Silmaril.Proofs.Jitawa.Heap

open Silmaril.Jitawa.Heap

namespace OrdMap

open Silmaril.Jitawa.Heap.OrdMap

variable {V : Type}

theorem sorted_tail {p : Nat × V} {l : OrdMap V} (h : Sorted (p :: l)) : Sorted l :=
  (List.pairwise_cons.mp h).2

theorem lookup_cons_self (k : Nat) (v : V) (l : OrdMap V) : lookup ((k, v) :: l) k = some v := by
  simp [lookup]

theorem lookup_cons_ne {k k' : Nat} (v : V) (l : OrdMap V) (h : k ≠ k') :
    lookup ((k', v) :: l) k = lookup l k := by
  simp [lookup, h]

theorem lookup_eq_none_of_lt {l : OrdMap V} {k : Nat} (h : ∀ p ∈ l, k < p.1) :
    lookup l k = none := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨k', v⟩ := p
    have hk : k ≠ k' := Nat.ne_of_lt (h _ List.mem_cons_self)
    rw [lookup_cons_ne v t hk]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- Below the head key of a sorted map there is nothing. -/
theorem lookup_lt_head {k' k : Nat} {v : V} {l : OrdMap V} (hs : Sorted ((k', v) :: l))
    (h : k < k') : lookup ((k', v) :: l) k = none := by
  apply lookup_eq_none_of_lt
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h
  · exact Nat.lt_trans h ((List.pairwise_cons.mp hs).1 p hp)

/-- The head key of a sorted map does not occur in its tail. -/
theorem lookup_tail_head {k : Nat} {v : V} {l : OrdMap V} (hs : Sorted ((k, v) :: l)) :
    lookup l k = none :=
  lookup_eq_none_of_lt fun p hp => (List.pairwise_cons.mp hs).1 p hp

theorem entryAt_self [DecidableEq V] (k : Nat) (o : Option V) : entryAt k o o = none := by
  cases o <;> simp [entryAt]

/-- Peeling one key off an existential over keys. -/
theorem exists_peel {α : Type} {f g : Nat → Option α} (k₀ : Nat) (hfg : ∀ k, k ≠ k₀ → f k = g k)
    (hg : g k₀ = none) (e : α) :
    (∃ k, f k = some e) ↔ (f k₀ = some e ∨ ∃ k, g k = some e) := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases h : k = k₀
    · subst h; exact .inl hk
    · exact .inr ⟨k, (hfg k h) ▸ hk⟩
  · rintro (h | ⟨k, hk⟩)
    · exact ⟨k₀, h⟩
    · have hne : k ≠ k₀ := by rintro rfl; rw [hg] at hk; cases hk
      exact ⟨k, (hfg k hne).symm ▸ hk⟩

variable [DecidableEq V]

theorem mem_added_iff {r : OrdMap V} (hr : Sorted r) (e : DiffEntry V) :
    e ∈ r.map (fun p => DiffEntry.added p.1 p.2) ↔
      ∃ k, entryAt k (lookup ([] : OrdMap V) k) (lookup r k) = some e := by
  induction r with
  | nil => simp [lookup, entryAt]
  | cons p t ih =>
    obtain ⟨k₀, v⟩ := p
    rw [exists_peel k₀ (g := fun k => entryAt k (lookup ([] : OrdMap V) k) (lookup t k))
      (fun k hk => by simp only [lookup_cons_ne v t hk]) (by simp [lookup_tail_head hr, lookup,
        entryAt]) e, ← ih (sorted_tail hr)]
    simp [lookup, entryAt, eq_comm]

theorem diff_spec : ∀ {l r : OrdMap V}, Sorted l → Sorted r → ∀ e : DiffEntry V,
    (e ∈ diff l r ↔ ∃ k, entryAt k (lookup l k) (lookup r k) = some e) := by
  intro l
  induction l with
  | nil =>
    intro r _ hr e
    rw [diff]
    exact mem_added_iff hr e
  | cons p l ihl =>
    obtain ⟨k₁, v₁⟩ := p
    intro r hl
    induction r with
    | nil =>
      intro _ e
      rw [diff, exists_peel k₁ (g := fun k => entryAt k (lookup l k) (lookup ([] : OrdMap V) k))
        (fun k hk => by simp only [lookup_cons_ne v₁ l hk])
        (by simp [lookup_tail_head hl, lookup, entryAt]) e,
        ← ihl (sorted_tail hl) (List.Pairwise.nil) e]
      simp [lookup, entryAt, eq_comm]
    | cons q r ihr =>
      obtain ⟨k₂, v₂⟩ := q
      intro hr e
      rw [diff]
      by_cases h₁₂ : k₁ < k₂
      · simp only [h₁₂, ite_true]
        rw [exists_peel k₁ (g := fun k => entryAt k (lookup l k) (lookup ((k₂, v₂) :: r) k))
          (fun k hk => by simp only [lookup_cons_ne v₁ l hk])
          (by simp [lookup_tail_head hl, lookup_lt_head hr h₁₂, entryAt]) e,
          ← ihl (sorted_tail hl) hr e, lookup_cons_self, lookup_lt_head hr h₁₂]
        simp [entryAt, eq_comm]
      · by_cases h₂₁ : k₂ < k₁
        · simp only [h₁₂, h₂₁, ite_true, ite_false]
          rw [exists_peel k₂ (g := fun k => entryAt k (lookup ((k₁, v₁) :: l) k) (lookup r k))
            (fun k hk => by simp only [lookup_cons_ne v₂ r hk])
            (by simp [lookup_tail_head hr, lookup_lt_head hl h₂₁, entryAt]) e,
            ← ihr (sorted_tail hr) e, lookup_cons_self, lookup_lt_head hl h₂₁]
          simp [entryAt, eq_comm]
        · have hk : k₂ = k₁ := by omega
          subst hk
          simp only [h₁₂, ite_false]
          rw [exists_peel k₂ (g := fun k => entryAt k (lookup l k) (lookup r k))
            (fun k hk => by simp only [lookup_cons_ne v₁ l hk, lookup_cons_ne v₂ r hk])
            (by simp [lookup_tail_head hr, lookup_tail_head hl, entryAt]) e,
            ← ihl (sorted_tail hl) (sorted_tail hr) e, lookup_cons_self, lookup_cons_self]
          by_cases hv : v₁ = v₂
          · subst hv; simp [entryAt]
          · simp [entryAt, hv, eq_comm]

theorem diff_eq_nil_iff {l r : OrdMap V} (hl : Sorted l) (hr : Sorted r) :
    diff l r = [] ↔ ∀ k, lookup l k = lookup r k := by
  constructor
  · intro h k
    cases hlk : lookup l k <;> cases hrk : lookup r k
    · rfl
    · have := (diff_spec hl hr _).mpr ⟨k, by rw [hlk, hrk]; rfl⟩
      rw [h] at this; cases this
    · have := (diff_spec hl hr _).mpr ⟨k, by rw [hlk, hrk]; rfl⟩
      rw [h] at this; cases this
    · rename_i v w
      by_cases hvw : v = w
      · rw [hvw]
      · have := (diff_spec hl hr (.modified k v w)).mpr ⟨k, by simp [hlk, hrk, entryAt, hvw]⟩
        rw [h] at this; cases this
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨k, hk⟩ := (diff_spec hl hr e).mp he
    rw [h k, entryAt_self] at hk
    cases hk

end OrdMap

end Silmaril.Proofs.Jitawa.Heap
