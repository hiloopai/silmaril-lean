module

public import Silmaril.SSA.MorphismCompleteness.CellLocality

import Silmaril.Proofs.SSA.MorphismCompleteness.CellSteps
import Silmaril.Proofs.SSA.MorphismCompleteness.CellValidity

/-!
# Sequential validity with reserved physical cells

New proofs for Neel Krishnaswami's §5.1, C1. See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace Silmaril.SSA.MorphismCompleteness.CellRules.ReservedHeap

open _root_.SSA Nom SepAlg Ref Std HeapTypicality Machine
open HeapTypicality.Reserved (encode decode cell implementation)
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N]

local notation "J" => Implementation.model (implementation N)
local notation "K" => implementation N
local notation "C" => reserved N

variable {Γ : Ctx sig} {k : sig.LTy} {w : Heap N}

variable {L : LTyR (implementation N).model Γ k}
    {P : Assn (implementation N).model Γ} {r s : RTm (implementation N).model Γ k .reg}

/-- Agreement for all thirteen schemas and primitive exchange. The two
safety hypotheses can use any exits. In particular they exclude ghost
accesses to physical cells that do not represent a logical value. -/
theorem agree (e : Rule K C (Reserved.specs N) P r s)
    (hr : ∀ γ h, h ∈ P.sat γ → ∀ g w, Join h g w → ¬ (J).M.Faults (r.den γ) w)
    (hs : ∀ γ h, h ∈ P.sat γ → ∀ g w, Join h g w → ¬ (J).M.Faults (s.den γ) w) :
    AgreeReg r s P :=
  Proofs.agree e hr hs

/-- Both triples together with agreement in every frame. -/
theorem valid (e : Rule K C (Reserved.specs N) P r s) (hr : TypReg L r P) (hs : TypReg L s P) :
    EqReg L r s P :=
  ⟨validReg_none_iff.mpr hr, validReg_none_iff.mpr hs,
    agree e (fun γ h a g w j => (hr γ h a g w j).1) (fun γ h a g w j => (hs γ h a g w j).1)⟩

theorem precise (l : Tm sig .pure Γ (.base .loc)) : FixIgnores.Precise (occupied K C l) :=
  Proofs.precise l

theorem functional (l : Tm sig .pure Γ (.base .loc)) (γ : (J).env Γ) :
    ((point K C (l.wk (B := (.base SBase.val : sig.Ty))) (.var .z)).fam γ).Functional :=
  Proofs.functional l γ

end Silmaril.SSA.MorphismCompleteness.CellRules.ReservedHeap
