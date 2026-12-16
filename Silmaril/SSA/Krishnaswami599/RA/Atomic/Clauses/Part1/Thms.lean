module

public import Silmaril.SSA.Krishnaswami599.RA.Atomic.Clauses.Defs
import Silmaril.Proofs.SSA.Krishnaswami599.RA.Atomic.Clauses.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Clauses.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

theorem allocAtHolds599.mono :
    ∀ {v D V p} {K K' : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .allocAt))}, (∀ D' V' b p', K
      D' V' b p' → K' D' V' b p') → allocAtHolds599 (𝔸 := 𝔸) semR app v D V p K → allocAtHolds599 (𝔸 := 𝔸)
      semR app v D V p K' :=
  @proof_allocAt599_mono 𝔸 _ _ Fam Fml _ _ semR app

theorem allocAtHolds599.grow :
    ∀ {v D V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .allocAt))}, allocAtHolds599 (𝔸 := 𝔸)
      semR app v D V p K → allocAtHolds599 (𝔸 := 𝔸) semR app v D V p fun D' V' b p' => D ⊆ D' ∧ K D' V'
      b p' :=
  @proof_allocAt599_grow 𝔸 _ _ Fam Fml _ _ semR app

theorem allocAtHolds599.weaken :
    ∀ {v D D₂ V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .allocAt))}, D ⊆ D₂ →
      allocAtHolds599 (𝔸 := 𝔸) semR app v D V p K → allocAtHolds599 (𝔸 := 𝔸) semR app v D₂ V p fun D' V' b
      p' => ∃ D₁, D₁ ⊆ D' ∧ K D₁ V' b p' :=
  @proof_allocAt599_weaken 𝔸 _ _ Fam Fml _ _ semR app

theorem allocAtHolds599.frame :
    ∀ {v D V} {p f pf : Part 𝔸 (CMem 𝔸 Fam) Fml} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr
      .allocAt))}, Join p f pf → allocAtHolds599 (𝔸 := 𝔸) semR app v D V p K → allocAtHolds599 (𝔸 := 𝔸)
      semR app v D V pf fun D' V' b pf' => ∃ p', Join p' f pf' ∧ K D' V' b p' :=
  @proof_allocAt599_frame 𝔸 _ _ Fam Fml _ _ semR app

theorem allocAtHolds599.above :
    ∀ {v D V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .allocAt))}, supp (𝔸 := 𝔸) V ⊆ D →
      allocAtHolds599 (𝔸 := 𝔸) semR app v D V p K → allocAtHolds599 (𝔸 := 𝔸) semR app v D V p fun D' V' b
      p' => V ≤ V' ∧ K D' V' b p' :=
  @proof_allocAt599_above 𝔸 _ _ Fam Fml _ _ semR app

/-- The clause of `alloc_at`, with its properties. -/
def allocAtCl599 : XCl 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml (.inr .allocAt) where
  holds := allocAtHolds599 (𝔸 := 𝔸) semR app
  mono := @allocAtHolds599.mono 𝔸 _ _ Fam Fml _ _ semR app
  grow := @allocAtHolds599.grow 𝔸 _ _ Fam Fml _ _ semR app
  weaken := @allocAtHolds599.weaken 𝔸 _ _ Fam Fml _ _ semR app
  frame := @allocAtHolds599.frame 𝔸 _ _ Fam Fml _ _ semR app
  above := @allocAtHolds599.above 𝔸 _ _ Fam Fml _ _ semR app

/-! ## The family, and RA-safety for the stage -/

/-- The clauses of the stage: one for each atomic operation, none for an action of step 1. -/
def atFam599 : XFam 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml
  | .inl _ => none
  | .inr .allocAt => some (allocAtCl599 semR app)
  | .inr .cas => some (casCl semR app)
  | .inr .xchg => some (xchgCl semR app)
  | .inr .unshare => some (unshareCl semR app)

/-- **RA-safety for the stage**: on the machine beside the cells, with the four clauses. -/
abbrev ASafe599 {X : Type} [Nominal 𝔸 X] : RSafeRel 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml X :=
  RSafeX (machC 𝔸 Fam) semR (atFam599 semR app)

variable {semR app} {X : Type} [Nominal 𝔸 X] {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X}
  {Sp : RPostS 𝔸 (CMem 𝔸 Fam) Fml} {D : Finset 𝔸} {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml}

/-- A node of `alloc_at` is RA-safe exactly if its clause holds of the safety of its subtrees. -/
theorem aSafe_allocAt_iff599 {v : Val 𝔸} {κ : 𝔸 → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} :
    ASafe599 semR app Q Sp D V
        (Tree.node ⟨.inl (.inr .allocAt), v⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) p ↔
      Supports (↑D : Set 𝔸)
          (Tree.node ⟨.inl (.inr .allocAt), v⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧
        allocAtHolds599 semR app v D V p fun D' V' b p' => ASafe599 semR app Q Sp D' V' (κ b) p' :=
  rSafeX_extra_iff (C := allocAtCl599 semR app) rfl

/-- A node of `cas` is RA-safe exactly if its clause holds of the safety of its subtrees. -/
theorem aSafe_cas_iff599 {a : 𝔸 × Val 𝔸 × Val 𝔸}
    {κ : Val 𝔸 ⊕ PUnit.{1} → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} :
    ASafe599 semR app Q Sp D V
        (Tree.node ⟨.inl (.inr .cas), a⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) p ↔
      Supports (↑D : Set 𝔸) (Tree.node ⟨.inl (.inr .cas), a⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧
        casHolds semR app a D V p fun D' V' b p' => ASafe599 semR app Q Sp D' V' (κ b) p' :=
  rSafeX_extra_iff (C := casCl semR app) rfl

/-- A node of `xchg` is RA-safe exactly if its clause holds of the safety of its subtrees. -/
theorem aSafe_xchg_iff599 {a : 𝔸 × Val 𝔸} {κ : Val 𝔸 → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} :
    ASafe599 semR app Q Sp D V
        (Tree.node ⟨.inl (.inr .xchg), a⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) p ↔
      Supports (↑D : Set 𝔸) (Tree.node ⟨.inl (.inr .xchg), a⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧
        xchgHolds semR app a D V p fun D' V' b p' => ASafe599 semR app Q Sp D' V' (κ b) p' :=
  rSafeX_extra_iff (C := xchgCl semR app) rfl

/-- A node of `unshare` is RA-safe exactly if its clause holds of the safety of its subtrees. -/
theorem aSafe_unshare_iff599 {l : 𝔸} {κ : Val 𝔸 → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} :
    ASafe599 semR app Q Sp D V
        (Tree.node ⟨.inl (.inr .unshare), l⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) p ↔
      Supports (↑D : Set 𝔸)
          (Tree.node ⟨.inl (.inr .unshare), l⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧
        unshareHolds semR app l D V p fun D' V' b p' => ASafe599 semR app Q Sp D' V' (κ b) p' :=
  rSafeX_extra_iff (C := unshareCl semR app) rfl

end Atomic

end RAV

end SSA
