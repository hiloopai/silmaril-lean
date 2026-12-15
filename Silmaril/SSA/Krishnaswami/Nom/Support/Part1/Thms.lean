module

public import Silmaril.SSA.Krishnaswami.Nom.Support.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Nom.Support.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Nom/Support.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Nom

open Equiv

variable {𝔸 : Type*} {X Y : Type*}

instance [DecidableEq 𝔸] [Nominal 𝔸 X] [Nominal 𝔸 Y] : Nominal 𝔸 (X × Y) where
  exists_supports := by exact proof_exists_supports_prod

instance [DecidableEq 𝔸] [Nominal 𝔸 X] [Nominal 𝔸 Y] : Nominal 𝔸 (X ⊕ Y) where
  exists_supports := by exact proof_exists_supports_sum

namespace Supports

variable [MulAction (FinPerm 𝔸) X] {s t : Set 𝔸} {x : X}

/-- (P1) Permutations that agree on a support of `x` have the same effect on `x`. -/
theorem smul_eq_of_eqOn (h : Supports s x) {π ρ : FinPerm 𝔸} (hπρ : ∀ a ∈ s, π a = ρ a) :
    π • x = ρ • x :=
  proof_smul_eq_of_eqOn h hπρ

/-- The image of a support of `x` supports `π • x`. -/
theorem smul (h : Supports s x) (π : FinPerm 𝔸) : Supports (π '' s) (π • x) :=
  proof_smul h π

end Supports

/-- (P5) An injective function from a finite set of names extends to a permutation, which
moves no name outside the set and its image. -/
theorem exists_perm_extend [DecidableEq 𝔸] (s : Finset 𝔸) (f : 𝔸 → 𝔸) (hf : Set.InjOn f s) :
    ∃ ρ : FinPerm 𝔸, (∀ a ∈ s, ρ a = f a) ∧ ∀ z, z ∉ s → (∀ a ∈ s, f a ≠ z) → ρ z = z :=
  proof_exists_perm_extend s f hf

section Least

variable [DecidableEq 𝔸] [Infinite 𝔸] [MulAction (FinPerm 𝔸) X] {x : X}

/-- A name that is outside one finite support can be removed from another. -/
theorem Supports.erase {s t : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) x) (ht : Supports (↑t : Set 𝔸) x)
    {a : 𝔸} (hat : a ∉ t) : Supports ((s.erase a : Finset 𝔸) : Set 𝔸) x :=
  Supports.proof_erase hs ht hat

/-- The intersection of two finite supports is a support. -/
theorem Supports.inter {s t : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) x) (ht : Supports (↑t : Set 𝔸) x) :
    Supports ((s ∩ t : Finset 𝔸) : Set 𝔸) x :=
  Supports.proof_inter hs ht

end Least

section Supp

variable [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] [Nominal 𝔸 Y]

open Classical in
theorem exists_least_supports (x : X) :
    ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) x ∧ ∀ t : Finset 𝔸, Supports (↑t : Set 𝔸) x → s ⊆ t :=
  proof_exists_least_supports x

/-- The support of `x`: its least finite support. -/
noncomputable def supp (x : X) : Finset 𝔸 := Classical.choose (exists_least_supports (𝔸 := 𝔸) x)

theorem supp_supports (x : X) : Supports (↑(supp (𝔸 := 𝔸) x) : Set 𝔸) x :=
  (Classical.choose_spec (exists_least_supports (𝔸 := 𝔸) x)).1

theorem supp_subset {x : X} {t : Finset 𝔸} (ht : Supports (↑t : Set 𝔸) x) : supp x ⊆ t :=
  (Classical.choose_spec (exists_least_supports (𝔸 := 𝔸) x)).2 t ht

/-- (P1) Permutations that agree on `supp x` have the same effect on `x`. -/
theorem smul_eq_of_eqOn_supp {x : X} {π ρ : FinPerm 𝔸} (h : ∀ a ∈ supp x, π a = ρ a) :
    π • x = ρ • x :=
  (supp_supports x).smul_eq_of_eqOn h

/-- A permutation that fixes `supp x` pointwise fixes `x`. -/
theorem smul_eq_of_fixes_supp {x : X} {π : FinPerm 𝔸} (h : ∀ a ∈ supp x, π a = a) : π • x = x :=
  supp_supports x π h

/-- (P3) An equivariant function does not enlarge supports. -/
theorem supp_map_subset (f : X → Y) (hf : ∀ (π : FinPerm 𝔸) (x : X), f (π • x) = π • f x) (x : X) :
    supp (𝔸 := 𝔸) (f x) ⊆ supp x :=
  supp_subset fun π hπ => by rw [← hf, smul_eq_of_fixes_supp hπ]

end Supp

end SSA.Nom
