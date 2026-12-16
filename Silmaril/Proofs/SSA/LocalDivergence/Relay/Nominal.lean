module

public import Silmaril.SSA.LocalDivergence.Relay.Nominal.Defs

/-! Least supports and register joins in Neel Krishnaswami's nominal pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section
namespace SSA.LocalDivergence.Relay.Proofs

open Nom SepAlg

/-- If fixing a value is equivalent to fixing each name in a finite set,
each of those names is itself supported by the least support of the value. -/
theorem supp_of_fixes {X : Type} [Nominal ℤ X] {x : X} {s : Finset ℤ}
    (h : ∀ π : FinPerm ℤ, π • x = x ↔ ∀ a ∈ s, π a = a) : supp x = s := by
  refine Finset.Subset.antisymm (supp_subset fun π hπ => (h π).2 hπ) ?_
  intro a ha
  have sub : supp (𝔸 := ℤ) a ⊆ supp x :=
    supp_subset fun π hπ => (h π).1 (supp_supports x π hπ) a ha
  rw [supp_name] at sub
  exact sub (Finset.mem_singleton_self a)

theorem join_register {m : Excl Msg} {g w : World} :
    Join (some m) g w ↔ g = none ∧ w = some m := by
  change OJoin (some m) g w ↔ _
  cases g with
  | none => simp [OJoin]
  | some b => simp [OJoin.some_some_iff, Excl.not_cjoin]

theorem w1 : NomSepAlg.W1 ℤ World := by
  intro h g w hj
  cases h with
  | none =>
    change w = g at hj
    rw [hj, supp_none, Finset.empty_union]
  | some m =>
    obtain ⟨rfl, rfl⟩ := join_register.mp hj
    rw [supp_none, Finset.union_empty]

end SSA.LocalDivergence.Relay.Proofs
