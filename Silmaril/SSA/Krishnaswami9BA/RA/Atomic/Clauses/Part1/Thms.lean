module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Clauses.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.RA.Atomic.Clauses.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Clauses.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/projects/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

/-- The clause of `alloc_at`, with its properties. -/
def allocAtCl : XCl 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml (.inr .allocAt) where
  holds := allocAtHolds (𝔸 := 𝔸) semR app
  mono := by
    rintro v D V p K K' hK ⟨Q, hP, pQ, p₀, hj, h⟩
    exact ⟨Q, hP, pQ, p₀, hj, fun l hl t ht => ⟨(h l hl t ht).1, fun p' hp' =>
      hK _ _ _ _ ((h l hl t ht).2 p' hp')⟩⟩
  grow := by
    rintro v D V p K ⟨Q, hP, pQ, p₀, hj, h⟩
    exact ⟨Q, hP, pQ, p₀, hj, fun l hl t ht => ⟨(h l hl t ht).1, fun p' hp' =>
      ⟨Finset.subset_insert l D, (h l hl t ht).2 p' hp'⟩⟩⟩
  weaken := by
    rintro v D D₂ V p K hD ⟨Q, hP, pQ, p₀, hj, h⟩
    refine ⟨Q, hP, pQ, p₀, hj, fun l hl t ht => ?_⟩
    have hl' : l ∉ D := fun h' => hl (hD h')
    exact ⟨(h l hl' t ht).1, fun p' hp' =>
      ⟨insert l D, Finset.insert_subset_insert l hD, (h l hl' t ht).2 p' hp'⟩⟩
  frame := by
    rintro v D V p f pf K hjf ⟨Q, hP, pQ, p₀, hj, h⟩
    obtain ⟨p₀f, h1, h2⟩ := join_assoc hj hjf
    refine ⟨Q, hP, pQ, p₀f, h2, fun l hl t ht => ⟨(h l hl t ht).1, fun p' hp' => ?_⟩⟩
    obtain ⟨p'', h3, h4⟩ := join_xchg h1 hp'
    exact ⟨p'', h4, (h l hl t ht).2 p'' h3⟩
  above := by
    rintro v D V p K hV ⟨Q, hP, pQ, p₀, hj, h⟩
    refine ⟨Q, hP, pQ, p₀, hj, fun l hl t ht => ⟨(h l hl t ht).1, fun p' hp' =>
      ⟨RA.View.le_set ?_, (h l hl t ht).2 p' hp'⟩⟩⟩
    rw [RA.View.ts_eq_zero fun h' => hl (hV h')]
    exact Nat.zero_le t

/-- The clause of `cas`, with its properties. -/
def casCl : XCl 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml (.inr .cas) where
  holds := casHolds (𝔸 := 𝔸) semR app
  mono := by
    rintro a D V p K K' hK ⟨c, p₀, hj, ht, hf, hw⟩
    refine ⟨c, p₀, hj, ht, fun x hx hs Vm => hK _ _ _ _ (hf x hx hs Vm),
      fun Vm t pQ hpQ p₁ hp₁ => ?_⟩
    obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t pQ hpQ p₁ hp₁
    exact ⟨pQ', p', h1, h2, hK _ _ _ _ h3⟩
  grow := by
    rintro a D V p K ⟨c, p₀, hj, ht, hf, hw⟩
    refine ⟨c, p₀, hj, ht, fun x hx hs Vm =>
      ⟨Finset.subset_union_left.trans Finset.subset_union_left, hf x hx hs Vm⟩,
      fun Vm t pQ hpQ p₁ hp₁ => ?_⟩
    obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t pQ hpQ p₁ hp₁
    exact ⟨pQ', p', h1, h2, Finset.subset_union_left.trans Finset.subset_union_left, h3⟩
  weaken := by
    rintro a D D₂ V p K hD ⟨c, p₀, hj, ht, hf, hw⟩
    refine ⟨c, p₀, hj, ht, fun x hx hs Vm => ⟨_, Finset.union_subset_union_left
      (Finset.union_subset_union_left hD), hf x hx hs Vm⟩, fun Vm t pQ hpQ p₁ hp₁ => ?_⟩
    obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t pQ hpQ p₁ hp₁
    exact ⟨pQ', p', h1, h2, _, Finset.union_subset_union_left
      (Finset.union_subset_union_left hD), h3⟩
  frame := by
    rintro a D V p f pf K hjf ⟨c, p₀, hj, ht, hf, hw⟩
    obtain ⟨p₀f, h1, h2⟩ := join_xchg hj hjf
    refine ⟨c, p₀f, h2, ht, fun x hx hs Vm => ⟨p, hjf, hf x hx hs Vm⟩,
      fun Vm t pQ hpQ p₁ hp₁ => ?_⟩
    obtain ⟨ppQ, h3, h4⟩ := join_xchg hjf hp₁
    obtain ⟨pQ', p', h5, h6, h7⟩ := hw Vm t pQ hpQ ppQ h3
    obtain ⟨p'f, h8, h9⟩ := join_assoc h5 h4
    exact ⟨pQ', p'f, h9, h6, p', h8, h7⟩
  above := by
    rintro a D V p K - ⟨c, p₀, hj, ht, hf, hw⟩
    refine ⟨c, p₀, hj, ht, fun x hx hs Vm => ⟨RA.View.le_sup_left V Vm, hf x hx hs Vm⟩,
      fun Vm t pQ hpQ p₁ hp₁ => ?_⟩
    obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t pQ hpQ p₁ hp₁
    exact ⟨pQ', p', h1, h2, (RA.View.le_sup_left V Vm).trans (RA.View.le_sup_left _ _), h3⟩

/-- The clause of `xchg`, with its properties. -/
def xchgCl : XCl 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml (.inr .xchg) where
  holds := xchgHolds (𝔸 := 𝔸) semR app
  mono := by
    rintro a D V p K K' hK ⟨c, p₀, hj, ht, hw⟩
    refine ⟨c, p₀, hj, ht, fun Vm t x pQ hpQ p₁ hp₁ => ?_⟩
    obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t x pQ hpQ p₁ hp₁
    exact ⟨pQ', p', h1, h2, hK _ _ _ _ h3⟩
  grow := by
    rintro a D V p K ⟨c, p₀, hj, ht, hw⟩
    refine ⟨c, p₀, hj, ht, fun Vm t x pQ hpQ p₁ hp₁ => ?_⟩
    obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t x pQ hpQ p₁ hp₁
    exact ⟨pQ', p', h1, h2, Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_left), h3⟩
  weaken := by
    rintro a D D₂ V p K hD ⟨c, p₀, hj, ht, hw⟩
    refine ⟨c, p₀, hj, ht, fun Vm t x pQ hpQ p₁ hp₁ => ?_⟩
    obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t x pQ hpQ p₁ hp₁
    exact ⟨pQ', p', h1, h2, _, Finset.union_subset_union_left (Finset.union_subset_union_left
      (Finset.union_subset_union_left hD)), h3⟩
  frame := by
    rintro a D V p f pf K hjf ⟨c, p₀, hj, ht, hw⟩
    obtain ⟨p₀f, h1, h2⟩ := join_xchg hj hjf
    refine ⟨c, p₀f, h2, ht, fun Vm t x pQ hpQ p₁ hp₁ => ?_⟩
    obtain ⟨ppQ, h3, h4⟩ := join_xchg hjf hp₁
    obtain ⟨pQ', p', h5, h6, h7⟩ := hw Vm t x pQ hpQ ppQ h3
    obtain ⟨p'f, h8, h9⟩ := join_assoc h5 h4
    exact ⟨pQ', p'f, h9, h6, p', h8, h7⟩
  above := by
    rintro a D V p K - ⟨c, p₀, hj, ht, hw⟩
    refine ⟨c, p₀, hj, ht, fun Vm t x pQ hpQ p₁ hp₁ => ?_⟩
    obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t x pQ hpQ p₁ hp₁
    exact ⟨pQ', p', h1, h2, (RA.View.le_sup_left V Vm).trans (RA.View.le_sup_left _ _), h3⟩

/-- The clause of `unshare`, with its properties. -/
def unshareCl : XCl 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml (.inr .unshare) where
  holds := unshareHolds (𝔸 := 𝔸) semR app
  mono := by
    rintro l D V p K K' hK ⟨Q, t₀, p₀, hj, ht₀, h⟩
    exact ⟨Q, t₀, p₀, hj, ht₀, fun Vm x pQ hpQ t ht hlt p₁ p' h1 h2 =>
      hK _ _ _ _ (h Vm x pQ hpQ t ht hlt p₁ p' h1 h2)⟩
  grow := by
    rintro l D V p K ⟨Q, t₀, p₀, hj, ht₀, h⟩
    exact ⟨Q, t₀, p₀, hj, ht₀, fun Vm x pQ hpQ t ht hlt p₁ p' h1 h2 =>
      ⟨Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left),
        h Vm x pQ hpQ t ht hlt p₁ p' h1 h2⟩⟩
  weaken := by
    rintro l D D₂ V p K hD ⟨Q, t₀, p₀, hj, ht₀, h⟩
    exact ⟨Q, t₀, p₀, hj, ht₀, fun Vm x pQ hpQ t ht hlt p₁ p' h1 h2 =>
      ⟨_, Finset.union_subset_union_left (Finset.union_subset_union_left
        (Finset.union_subset_union_left hD)), h Vm x pQ hpQ t ht hlt p₁ p' h1 h2⟩⟩
  frame := by
    rintro l D V p f pf K hjf ⟨Q, t₀, p₀, hj, ht₀, h⟩
    obtain ⟨p₀f, h1, h2⟩ := join_xchg hj hjf
    refine ⟨Q, t₀, p₀f, h2, ht₀, fun Vm x pQ hpQ t ht hlt p₁' p' hp₁ hp' => ?_⟩
    obtain ⟨p₁, h3, h4⟩ := join_xchg h1 hp₁
    obtain ⟨p'', h5, h6⟩ := join_xchg h4 hp'
    exact ⟨p'', h6, h Vm x pQ hpQ t ht hlt p₁ p'' h3 h5⟩
  above := by
    rintro l D V p K - ⟨Q, t₀, p₀, hj, ht₀, h⟩
    exact ⟨Q, t₀, p₀, hj, ht₀, fun Vm x pQ hpQ t ht hlt p₁ p' h1 h2 =>
      ⟨(RA.View.le_sup_left V Vm).trans (RA.View.le_set (Nat.le_of_lt hlt)),
        h Vm x pQ hpQ t ht hlt p₁ p' h1 h2⟩⟩

/-! ## The family, and RA-safety for the stage -/

/-- The clauses of the stage: one for each atomic operation, none for an action of step 1. -/
def atFam : XFam 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml
  | .inl _ => none
  | .inr .allocAt => some (allocAtCl semR app)
  | .inr .cas => some (casCl semR app)
  | .inr .xchg => some (xchgCl semR app)
  | .inr .unshare => some (unshareCl semR app)

/-- **RA-safety for the stage**: on the machine beside the cells, with the four clauses. -/
abbrev ASafe {X : Type} [Nominal 𝔸 X] : RSafeRel 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml X :=
  RSafeX (machC 𝔸 Fam) semR (atFam semR app)

variable {semR app} {X : Type} [Nominal 𝔸 X] {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X}
  {Sp : RPostS 𝔸 (CMem 𝔸 Fam) Fml} {D : Finset 𝔸} {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml}

/-- A node of `alloc_at` is RA-safe exactly if its clause holds of the safety of its subtrees. -/
theorem aSafe_allocAt_iff {v : Val 𝔸} {κ : 𝔸 → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} :
    ASafe semR app Q Sp D V
        (Tree.node ⟨.inl (.inr .allocAt), v⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) p ↔
      Supports (↑D : Set 𝔸)
          (Tree.node ⟨.inl (.inr .allocAt), v⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧
        allocAtHolds semR app v D V p fun D' V' b p' => ASafe semR app Q Sp D' V' (κ b) p' :=
  rSafeX_extra_iff (C := allocAtCl semR app) rfl

/-- A node of `cas` is RA-safe exactly if its clause holds of the safety of its subtrees. -/
theorem aSafe_cas_iff {a : 𝔸 × Val 𝔸 × Val 𝔸}
    {κ : Val 𝔸 ⊕ PUnit.{1} → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} :
    ASafe semR app Q Sp D V
        (Tree.node ⟨.inl (.inr .cas), a⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) p ↔
      Supports (↑D : Set 𝔸) (Tree.node ⟨.inl (.inr .cas), a⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧
        casHolds semR app a D V p fun D' V' b p' => ASafe semR app Q Sp D' V' (κ b) p' :=
  rSafeX_extra_iff (C := casCl semR app) rfl

/-- A node of `xchg` is RA-safe exactly if its clause holds of the safety of its subtrees. -/
theorem aSafe_xchg_iff {a : 𝔸 × Val 𝔸} {κ : Val 𝔸 → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} :
    ASafe semR app Q Sp D V
        (Tree.node ⟨.inl (.inr .xchg), a⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) p ↔
      Supports (↑D : Set 𝔸) (Tree.node ⟨.inl (.inr .xchg), a⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧
        xchgHolds semR app a D V p fun D' V' b p' => ASafe semR app Q Sp D' V' (κ b) p' :=
  rSafeX_extra_iff (C := xchgCl semR app) rfl

/-- A node of `unshare` is RA-safe exactly if its clause holds of the safety of its subtrees. -/
theorem aSafe_unshare_iff {l : 𝔸} {κ : Val 𝔸 → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} :
    ASafe semR app Q Sp D V
        (Tree.node ⟨.inl (.inr .unshare), l⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) p ↔
      Supports (↑D : Set 𝔸)
          (Tree.node ⟨.inl (.inr .unshare), l⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧
        unshareHolds semR app l D V p fun D' V' b p' => ASafe semR app Q Sp D' V' (κ b) p' :=
  rSafeX_extra_iff (C := unshareCl semR app) rfl

end Atomic

end RAV

end SSA
