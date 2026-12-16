module

public import Silmaril.SSA.Refinement.SchedulerAdequacy.Defs

/-! Support of the live code alone. Adapted from Neel Krishnaswami’s
`Pool.Step.supports` with no hypothesis on separation of name supports.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.SchedulerAdequacy

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

namespace Proofs

abbrev Live (P : 𝔸 → Tree (thrSigF 𝔸 Fml S).R X → Prop)
    (m : FMap 𝔸 (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml)) :=
  ∀ t c p, m.val t = some (c, p) → P t c

variable {m : FMap 𝔸 (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml)}
  {P : 𝔸 → Tree (thrSigF 𝔸 Fml S).R X → Prop}
  {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Infinite 𝔸] [NomSepAlg 𝔸 W] in
theorem live_insert (h : Live P m) (hc : P t c) :
    Live P (m.insert t (c, p)) := by
  intro i tr r hi
  by_cases e : i = t
  · subst i
    rw [FMap.val_insert_self] at hi
    exact (Prod.mk.inj (Option.some.inj hi)).1 ▸ hc
  · rw [FMap.val_insert_of_ne _ e] at hi
    exact h _ _ _ hi

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Infinite 𝔸] [NomSepAlg 𝔸 W] in
theorem live_erase (h : Live P m) : Live P (m.erase t) := by
  intro i tr r hi
  by_cases e : i = t
  · subst i
    simp at hi
  · exact h _ _ _ ((FMap.val_erase_of_ne _ e).symm.trans hi)

theorem treeNames_step {B N : Finset 𝔸} (hs : TreeNames D σ) (st : Step M sem σ g t B N σ') :
    TreeNames (D ∪ N) σ' := by
  have old : Live (fun _ c => Supports (↑(D ∪ N) : Set 𝔸) c) σ.pool := fun i tr p hp =>
    (hs i tr p hp).mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have unit : Supports (↑(D ∪ N) : Set 𝔸) PUnit.unit.{u + 1} := fun _ _ => rfl
  cases st with
  | @base k v κ p e z B b w' h' ht _ _ _ _ =>
    have hb : Supports (↑(D ∪ (supp z.1 ∪ supp (b, w'))) : Set 𝔸) b :=
      (supp_supports b).mono (Finset.coe_subset.mpr (by rw [supp_prod]; grind))
    exact live_insert old (Tree.supports_sub_of_supports (hs _ _ _ ht) Finset.subset_union_left hb)
  | @fork P Q κ p pc pp pp' z a T' ht _ _ _ _ _ _ _ _ =>
    have hp : Supports (↑(D ∪ {a}) : Set 𝔸) (Sum.inl a : 𝔸 ⊕ PUnit.{u + 1}) :=
      fun _ fix => congrArg Sum.inl (fix a (by simp))
    have hc : Supports (↑(D ∪ {a}) : Set 𝔸) (Sum.inr PUnit.unit : 𝔸 ⊕ PUnit.{u + 1}) :=
      fun _ _ => rfl
    exact live_insert
      (live_insert old (Tree.supports_sub_of_supports (hs _ _ _ ht) Finset.subset_union_left hc))
      (Tree.supports_sub_of_supports (hs _ _ _ ht) Finset.subset_union_left hp)
  | @newlock R κ p r p' ℓ T' ht _ =>
    have hl : Supports (↑(D ∪ {ℓ}) : Set 𝔸) ℓ := fun _ fix => fix ℓ (by simp)
    exact live_insert old (Tree.supports_sub_of_supports (hs _ _ _ ht) Finset.subset_union_left hl)
  | ret | stop | stopRest => exact live_erase old
  | join ht _ | detach ht _ | acquire ht _ | release ht _ | destroy ht _ =>
    exact live_insert old (Tree.supports_sub_of_supports (hs _ _ _ ht) Finset.subset_union_left unit)

variable {E : Pool.Env 𝔸 W Fml X} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

theorem treeNames_one {T : Tbl 𝔸 W Fml} {o : Option Fml} (hc : Supports (↑D : Set 𝔸) c) :
    TreeNames D (Cfg.one T t c p o) := by
  intro i d r hi
  obtain rfl : i = t := Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some hi)
  exact (Prod.mk.inj (Option.some.inj ((FMap.val_single_self ..).symm.trans hi))).1 ▸ hc

theorem treeNames_reach (hs : TreeNames u.1 u.2.1) (path : (sys M sem E).Reach u v) :
    TreeNames v.1 v.2.1 := by
  induction path with
  | refl => exact hs
  | tail _ tr ih =>
    rcases tr with step | ⟨_, move⟩
    · cases step with
      | mk _ st _ =>
        exact fun t c p h => (treeNames_step ih st t c p h).mono
          (Finset.coe_subset.mpr Finset.subset_union_left)
    · cases move with
      | mk _ _ act _ _ =>
        intro t c p h
        exact (ih t c p (act.pool_eq ▸ h)).mono
          (Finset.coe_subset.mpr (Finset.subset_union_left.trans Finset.subset_union_left))

end Proofs

end SSA.Refinement.SchedulerAdequacy
