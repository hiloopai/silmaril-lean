module

public import Silmaril.SSA.ThreadCounterexamples.Defs

/-!
# Comparing a pair of private names

New proofs for Neel Krishnaswami's nominal result type. One permutation
acts on both returned identifiers and on the heap.
-/

namespace SSA.ThreadCounterexamples.Proofs

open Nom SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {a b c d : 𝔸} {w : Heap 𝔸}

public theorem sameID_mk (B : Finset 𝔸) (a b : 𝔸) (w : Heap 𝔸) :
    SameID (Res.mk B ((a, b), w)) ↔ a = b := by
  constructor
  · rintro ⟨C, x, v, h⟩
    obtain ⟨π, he, _⟩ := Res.mk_eq_mk.mp h
    have hy : (π a, π b) = (x, x) := congrArg Prod.fst he
    exact π.toPerm.injective ((Prod.mk.inj hy).1.trans (Prod.mk.inj hy).2.symm)
  · rintro rfl
    exact ⟨B, a, w, rfl⟩

omit [Infinite 𝔸] in
private theorem swap_fixes {D : Finset 𝔸} (ha : a ∉ D) (hb : b ∉ D) :
    ∀ x ∈ D, FinPerm.swap a b x = x := by
  intro x hx
  exact FinPerm.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hx)) (fun h => hb (h ▸ hx))

omit [Infinite 𝔸] in
private theorem match_pair {D : Finset 𝔸} (ha : a ∉ D) (hb : b ∉ D)
    (hc : c ∉ D) (hd : d ∉ D) (he : a = b ↔ c = d) :
    ∃ π : FinPerm 𝔸, π a = c ∧ π b = d ∧ ∀ x ∈ D, π x = x := by
  let ρ := FinPerm.swap a c
  have hρ : ρ a = c := FinPerm.swap_apply_left a c
  have hr : ∀ x ∈ D, ρ x = x := swap_fixes ha hc
  by_cases h : a = b
  · exact ⟨ρ, hρ, by rw [← h, hρ, he.mp h], hr⟩
  have hbc : c ≠ ρ b := fun e => h (ρ.toPerm.injective (hρ.trans e))
  have hb' : ρ b ∉ D := by
    intro e
    exact hb (ρ.toPerm.injective (hr _ e) ▸ e)
  let τ := FinPerm.swap (ρ b) d
  refine ⟨τ * ρ, ?_, FinPerm.swap_apply_left _ _, ?_⟩
  · change τ (ρ a) = c
    rw [hρ]
    exact FinPerm.swap_apply_of_ne_of_ne hbc (mt he.mpr h)
  · intro x hx
    change τ (ρ x) = x
    rw [hr x hx]
    exact swap_fixes hb' hd x hx

public theorem private_pair_eq (ha : a ∉ supp w) (hb : b ∉ supp w)
    (hc : c ∉ supp w) (hd : d ∉ supp w) :
    Res.mk {b, a} ((a, b), w) = Res.mk {d, c} ((c, d), w) ↔ (a = b ↔ c = d) := by
  constructor
  · intro h
    rw [← sameID_mk {b, a} a b w, h, sameID_mk]
  · intro h
    obtain ⟨π, hac, hbd, hw⟩ := match_pair ha hb hc hd h
    apply Res.mk_eq_mk.mpr
    refine ⟨π, ?_, ?_⟩
    · change ((π a, π b), π • w) = ((c, d), w)
      rw [hac, hbd, supp_supports w π hw]
    · intro x hx
      rw [supp_prod, supp_prod, supp_name, supp_name] at hx
      simp only [Finset.mem_union, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl) | hx
      · simp [hac]
      · simp [hbd]
      · have hn : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d :=
          ⟨fun e => ha (e ▸ hx), fun e => hb (e ▸ hx), fun e => hc (e ▸ hx), fun e => hd (e ▸ hx)⟩
        simp [hw x hx, hn]

end SSA.ThreadCounterexamples.Proofs
