module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Clauses.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.RA.Atomic.Clauses.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Clauses.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

theorem allocAtHolds.mono :
    ∀ {v D V p} {K K' : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .allocAt))}, (∀ D' V' b p', K
      D' V' b p' → K' D' V' b p') → allocAtHolds (𝔸 := 𝔸) semR app v D V p K → allocAtHolds (𝔸 := 𝔸)
      semR app v D V p K' :=
  @proof_allocAt_mono 𝔸 _ _ Fam Fml _ _ semR app

theorem allocAtHolds.grow :
    ∀ {v D V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .allocAt))}, allocAtHolds (𝔸 := 𝔸)
      semR app v D V p K → allocAtHolds (𝔸 := 𝔸) semR app v D V p fun D' V' b p' => D ⊆ D' ∧ K D' V'
      b p' :=
  @proof_allocAt_grow 𝔸 _ _ Fam Fml _ _ semR app

theorem allocAtHolds.weaken :
    ∀ {v D D₂ V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .allocAt))}, D ⊆ D₂ →
      allocAtHolds (𝔸 := 𝔸) semR app v D V p K → allocAtHolds (𝔸 := 𝔸) semR app v D₂ V p fun D' V' b
      p' => ∃ D₁, D₁ ⊆ D' ∧ K D₁ V' b p' :=
  @proof_allocAt_weaken 𝔸 _ _ Fam Fml _ _ semR app

theorem allocAtHolds.frame :
    ∀ {v D V} {p f pf : Part 𝔸 (CMem 𝔸 Fam) Fml} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr
      .allocAt))}, Join p f pf → allocAtHolds (𝔸 := 𝔸) semR app v D V p K → allocAtHolds (𝔸 := 𝔸)
      semR app v D V pf fun D' V' b pf' => ∃ p', Join p' f pf' ∧ K D' V' b p' :=
  @proof_allocAt_frame 𝔸 _ _ Fam Fml _ _ semR app

theorem allocAtHolds.above :
    ∀ {v D V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .allocAt))}, supp (𝔸 := 𝔸) V ⊆ D →
      allocAtHolds (𝔸 := 𝔸) semR app v D V p K → allocAtHolds (𝔸 := 𝔸) semR app v D V p fun D' V' b
      p' => V ≤ V' ∧ K D' V' b p' :=
  @proof_allocAt_above 𝔸 _ _ Fam Fml _ _ semR app

/-- The clause of `alloc_at`, with its properties. -/
def allocAtCl : XCl 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml (.inr .allocAt) where
  holds := allocAtHolds (𝔸 := 𝔸) semR app
  mono := @allocAtHolds.mono 𝔸 _ _ Fam Fml _ _ semR app
  grow := @allocAtHolds.grow 𝔸 _ _ Fam Fml _ _ semR app
  weaken := @allocAtHolds.weaken 𝔸 _ _ Fam Fml _ _ semR app
  frame := @allocAtHolds.frame 𝔸 _ _ Fam Fml _ _ semR app
  above := @allocAtHolds.above 𝔸 _ _ Fam Fml _ _ semR app

theorem casHolds.mono :
    ∀ {v D V p} {K K' : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .cas))}, (∀ D' V' b p', K D' V'
      b p' → K' D' V' b p') → casHolds (𝔸 := 𝔸) semR app v D V p K → casHolds (𝔸 := 𝔸) semR app v D
      V p K' :=
  @proof_cas_mono 𝔸 _ _ Fam Fml _ _ semR app

theorem casHolds.grow :
    ∀ {v D V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .cas))}, casHolds (𝔸 := 𝔸) semR
      app v D V p K → casHolds (𝔸 := 𝔸) semR app v D V p fun D' V' b p' => D ⊆ D' ∧ K D' V' b p' :=
  @proof_cas_grow 𝔸 _ _ Fam Fml _ _ semR app

theorem casHolds.weaken :
    ∀ {v D D₂ V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .cas))}, D ⊆ D₂ → casHolds (𝔸
      := 𝔸) semR app v D V p K → casHolds (𝔸 := 𝔸) semR app v D₂ V p fun D' V' b p' => ∃ D₁, D₁ ⊆ D'
      ∧ K D₁ V' b p' :=
  @proof_cas_weaken 𝔸 _ _ Fam Fml _ _ semR app

theorem casHolds.frame :
    ∀ {v D V} {p f pf : Part 𝔸 (CMem 𝔸 Fam) Fml} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr
      .cas))}, Join p f pf → casHolds (𝔸 := 𝔸) semR app v D V p K → casHolds (𝔸 := 𝔸) semR app v D V
      pf fun D' V' b pf' => ∃ p', Join p' f pf' ∧ K D' V' b p' :=
  @proof_cas_frame 𝔸 _ _ Fam Fml _ _ semR app

theorem casHolds.above :
    ∀ {v D V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .cas))}, supp (𝔸 := 𝔸) V ⊆ D →
      casHolds (𝔸 := 𝔸) semR app v D V p K → casHolds (𝔸 := 𝔸) semR app v D V p fun D' V' b p' => V
      ≤ V' ∧ K D' V' b p' :=
  @proof_cas_above 𝔸 _ _ Fam Fml _ _ semR app

/-- The clause of `cas`, with its properties. -/
def casCl : XCl 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml (.inr .cas) where
  holds := casHolds (𝔸 := 𝔸) semR app
  mono := @casHolds.mono 𝔸 _ _ Fam Fml _ _ semR app
  grow := @casHolds.grow 𝔸 _ _ Fam Fml _ _ semR app
  weaken := @casHolds.weaken 𝔸 _ _ Fam Fml _ _ semR app
  frame := @casHolds.frame 𝔸 _ _ Fam Fml _ _ semR app
  above := @casHolds.above 𝔸 _ _ Fam Fml _ _ semR app

theorem xchgHolds.mono :
    ∀ {v D V p} {K K' : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .xchg))}, (∀ D' V' b p', K D'
      V' b p' → K' D' V' b p') → xchgHolds (𝔸 := 𝔸) semR app v D V p K → xchgHolds (𝔸 := 𝔸) semR app
      v D V p K' :=
  @proof_xchg_mono 𝔸 _ _ Fam Fml _ _ semR app

theorem xchgHolds.grow :
    ∀ {v D V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .xchg))}, xchgHolds (𝔸 := 𝔸) semR
      app v D V p K → xchgHolds (𝔸 := 𝔸) semR app v D V p fun D' V' b p' => D ⊆ D' ∧ K D' V' b p' :=
  @proof_xchg_grow 𝔸 _ _ Fam Fml _ _ semR app

theorem xchgHolds.weaken :
    ∀ {v D D₂ V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .xchg))}, D ⊆ D₂ → xchgHolds (𝔸
      := 𝔸) semR app v D V p K → xchgHolds (𝔸 := 𝔸) semR app v D₂ V p fun D' V' b p' => ∃ D₁, D₁ ⊆
      D' ∧ K D₁ V' b p' :=
  @proof_xchg_weaken 𝔸 _ _ Fam Fml _ _ semR app

theorem xchgHolds.frame :
    ∀ {v D V} {p f pf : Part 𝔸 (CMem 𝔸 Fam) Fml} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr
      .xchg))}, Join p f pf → xchgHolds (𝔸 := 𝔸) semR app v D V p K → xchgHolds (𝔸 := 𝔸) semR app v
      D V pf fun D' V' b pf' => ∃ p', Join p' f pf' ∧ K D' V' b p' :=
  @proof_xchg_frame 𝔸 _ _ Fam Fml _ _ semR app

theorem xchgHolds.above :
    ∀ {v D V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .xchg))}, supp (𝔸 := 𝔸) V ⊆ D →
      xchgHolds (𝔸 := 𝔸) semR app v D V p K → xchgHolds (𝔸 := 𝔸) semR app v D V p fun D' V' b p' =>
      V ≤ V' ∧ K D' V' b p' :=
  @proof_xchg_above 𝔸 _ _ Fam Fml _ _ semR app

/-- The clause of `xchg`, with its properties. -/
def xchgCl : XCl 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml (.inr .xchg) where
  holds := xchgHolds (𝔸 := 𝔸) semR app
  mono := @xchgHolds.mono 𝔸 _ _ Fam Fml _ _ semR app
  grow := @xchgHolds.grow 𝔸 _ _ Fam Fml _ _ semR app
  weaken := @xchgHolds.weaken 𝔸 _ _ Fam Fml _ _ semR app
  frame := @xchgHolds.frame 𝔸 _ _ Fam Fml _ _ semR app
  above := @xchgHolds.above 𝔸 _ _ Fam Fml _ _ semR app

theorem unshareHolds.mono :
    ∀ {v D V p} {K K' : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .unshare))}, (∀ D' V' b p', K
      D' V' b p' → K' D' V' b p') → unshareHolds (𝔸 := 𝔸) semR app v D V p K → unshareHolds (𝔸 := 𝔸)
      semR app v D V p K' :=
  @proof_unshare_mono 𝔸 _ _ Fam Fml _ _ semR app

theorem unshareHolds.grow :
    ∀ {v D V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .unshare))}, unshareHolds (𝔸 := 𝔸)
      semR app v D V p K → unshareHolds (𝔸 := 𝔸) semR app v D V p fun D' V' b p' => D ⊆ D' ∧ K D' V'
      b p' :=
  @proof_unshare_grow 𝔸 _ _ Fam Fml _ _ semR app

theorem unshareHolds.weaken :
    ∀ {v D D₂ V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .unshare))}, D ⊆ D₂ →
      unshareHolds (𝔸 := 𝔸) semR app v D V p K → unshareHolds (𝔸 := 𝔸) semR app v D₂ V p fun D' V' b
      p' => ∃ D₁, D₁ ⊆ D' ∧ K D₁ V' b p' :=
  @proof_unshare_weaken 𝔸 _ _ Fam Fml _ _ semR app

theorem unshareHolds.frame :
    ∀ {v D V} {p f pf : Part 𝔸 (CMem 𝔸 Fam) Fml} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr
      .unshare))}, Join p f pf → unshareHolds (𝔸 := 𝔸) semR app v D V p K → unshareHolds (𝔸 := 𝔸)
      semR app v D V pf fun D' V' b pf' => ∃ p', Join p' f pf' ∧ K D' V' b p' :=
  @proof_unshare_frame 𝔸 _ _ Fam Fml _ _ semR app

theorem unshareHolds.above :
    ∀ {v D V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .unshare))}, supp (𝔸 := 𝔸) V ⊆ D →
      unshareHolds (𝔸 := 𝔸) semR app v D V p K → unshareHolds (𝔸 := 𝔸) semR app v D V p fun D' V' b
      p' => V ≤ V' ∧ K D' V' b p' :=
  @proof_unshare_above 𝔸 _ _ Fam Fml _ _ semR app

/-- The clause of `unshare`, with its properties. -/
def unshareCl : XCl 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml (.inr .unshare) where
  holds := unshareHolds (𝔸 := 𝔸) semR app
  mono := @unshareHolds.mono 𝔸 _ _ Fam Fml _ _ semR app
  grow := @unshareHolds.grow 𝔸 _ _ Fam Fml _ _ semR app
  weaken := @unshareHolds.weaken 𝔸 _ _ Fam Fml _ _ semR app
  frame := @unshareHolds.frame 𝔸 _ _ Fam Fml _ _ semR app
  above := @unshareHolds.above 𝔸 _ _ Fam Fml _ _ semR app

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
