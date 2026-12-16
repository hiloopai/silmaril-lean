module

public import Silmaril.SSA.Krishnaswami.Nom.FinPerm.Thms

/-!
# Pure tests of names

New proofs for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md`
§1.1. The outputs of the tests carry the trivial permutation action.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.LawsAudit.Names.Proofs

open Nom FinPerm

variable {𝔸 X : Type*} [DecidableEq 𝔸]

/-- A map to numbers or any other name-free data can only be constant. -/
theorem unary (f : 𝔸 → X) (hf : ∀ (π : FinPerm 𝔸) a, f (π a) = f a) (a b : 𝔸) :
    f a = f b := by
  simpa using hf (swap b a) b

/-- An equivariant binary test depends only on whether its arguments coincide. -/
theorem binary (f : 𝔸 → 𝔸 → X) (hf : ∀ (π : FinPerm 𝔸) a b, f (π a) (π b) = f a b)
    {a b c d : 𝔸} (h : a = b ↔ c = d) : f a b = f c d := by
  have e := hf (swap a c) a b
  rw [swap_apply_left] at e
  rw [← e]
  by_cases ab : a = b
  · rw [← ab, ← h.mp ab, swap_apply_left]
  · have cb : c ≠ swap a c b := by
      intro k
      exact ab ((swap a c).injective ((swap_apply_left a c).trans k))
    have t := hf (swap (swap a c b) d) c (swap a c b)
    rw [swap_apply_of_ne_of_ne cb (mt h.mpr ab), swap_apply_left] at t
    exact t.symm

/-- No strict ordering can compare two names equivariantly. -/
theorem no_order (r : 𝔸 → 𝔸 → Prop) (hr : ∀ (π : FinPerm 𝔸) a b, r a b → r (π a) (π b))
    (asymm : ∀ a b, r a b → ¬ r b a) (a b : 𝔸) : ¬ r a b := by
  intro h
  apply asymm a b h
  simpa using hr (swap a b) a b h

/-- A name cannot be a closed equivariant constant. -/
theorem no_constant [Nontrivial 𝔸] (a : 𝔸) : ¬ ∀ π : FinPerm 𝔸, π a = a := by
  intro h
  obtain ⟨b, hb⟩ := exists_ne a
  exact hb ((swap_apply_left a b).symm.trans (h (swap a b)))

end SSA.LawsAudit.Names.Proofs
