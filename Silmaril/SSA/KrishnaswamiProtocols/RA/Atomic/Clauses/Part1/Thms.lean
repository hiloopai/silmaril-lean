module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Clauses.Defs
import Silmaril.Proofs.SSA.KrishnaswamiProtocols.RA.Atomic.Clauses.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Clauses.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

/-- The clause of `alloc_at`, with its properties. -/
def Protocols.allocAtCl : XCl 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml (.inr .allocAt) where
  holds := Protocols.allocAtHolds (𝔸 := 𝔸) semR app
  mono := by exact (Protocols.proof_allocAtCl semR app).mono
  grow := by exact (Protocols.proof_allocAtCl semR app).grow
  weaken := by exact (Protocols.proof_allocAtCl semR app).weaken
  frame := by exact (Protocols.proof_allocAtCl semR app).frame
  above := by exact (Protocols.proof_allocAtCl semR app).above

/-! ## The family, and RA-safety for the stage -/

/-- The clauses of the stage: one for each atomic operation, none for an action of step 1. -/
def Protocols.atFam : XFam 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml
  | .inl _ => none
  | .inr .allocAt => some (Protocols.allocAtCl semR app)
  | .inr .cas => some (casCl semR app)
  | .inr .xchg => some (xchgCl semR app)
  | .inr .unshare => some (unshareCl semR app)

/-- **RA-safety for the stage**: on the machine beside the cells, with the four clauses. -/
abbrev Protocols.ASafe {X : Type} [Nominal 𝔸 X] : RSafeRel 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml X :=
  RSafeX (machC 𝔸 Fam) semR (Protocols.atFam semR app)

variable {semR app} {X : Type} [Nominal 𝔸 X] {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X}
  {Sp : RPostS 𝔸 (CMem 𝔸 Fam) Fml} {D : Finset 𝔸} {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml}

/-- A node of `alloc_at` is RA-safe exactly if its clause holds of the safety of its subtrees. -/
theorem Protocols.aSafe_allocAt_iff {v : Val 𝔸} {κ : 𝔸 → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} :
    Protocols.ASafe semR app Q Sp D V
        (Tree.node ⟨.inl (.inr .allocAt), v⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) p ↔
      Supports (↑D : Set 𝔸)
          (Tree.node ⟨.inl (.inr .allocAt), v⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧
        Protocols.allocAtHolds semR app v D V p fun D' V' b p' => Protocols.ASafe semR app Q Sp D' V' (κ b) p' :=
  rSafeX_extra_iff (C := Protocols.allocAtCl semR app) rfl

/-- A node of `cas` is RA-safe exactly if its clause holds of the safety of its subtrees. -/
theorem Protocols.aSafe_cas_iff {a : 𝔸 × Val 𝔸 × Val 𝔸}
    {κ : Val 𝔸 ⊕ PUnit.{1} → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} :
    Protocols.ASafe semR app Q Sp D V
        (Tree.node ⟨.inl (.inr .cas), a⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) p ↔
      Supports (↑D : Set 𝔸) (Tree.node ⟨.inl (.inr .cas), a⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧
        casHolds semR app a D V p fun D' V' b p' => Protocols.ASafe semR app Q Sp D' V' (κ b) p' :=
  rSafeX_extra_iff (C := casCl semR app) rfl

/-- A node of `xchg` is RA-safe exactly if its clause holds of the safety of its subtrees. -/
theorem Protocols.aSafe_xchg_iff {a : 𝔸 × Val 𝔸} {κ : Val 𝔸 → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} :
    Protocols.ASafe semR app Q Sp D V
        (Tree.node ⟨.inl (.inr .xchg), a⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) p ↔
      Supports (↑D : Set 𝔸) (Tree.node ⟨.inl (.inr .xchg), a⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧
        xchgHolds semR app a D V p fun D' V' b p' => Protocols.ASafe semR app Q Sp D' V' (κ b) p' :=
  rSafeX_extra_iff (C := xchgCl semR app) rfl

/-- A node of `unshare` is RA-safe exactly if its clause holds of the safety of its subtrees. -/
theorem Protocols.aSafe_unshare_iff {l : 𝔸} {κ : Val 𝔸 → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} :
    Protocols.ASafe semR app Q Sp D V
        (Tree.node ⟨.inl (.inr .unshare), l⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) p ↔
      Supports (↑D : Set 𝔸)
          (Tree.node ⟨.inl (.inr .unshare), l⟩ κ : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧
        unshareHolds semR app l D V p fun D' V' b p' => Protocols.ASafe semR app Q Sp D' V' (κ b) p' :=
  rSafeX_extra_iff (C := unshareCl semR app) rfl

end Atomic

end RAV

end SSA
