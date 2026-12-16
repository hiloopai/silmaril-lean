module

public import Silmaril.SSA.KrishnaswamiErasure.RA.Atomic.StageRel.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.RA.EraseTyped.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.RA.SafetyInst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageOps.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV

/-- The annotation of an operation on a shared location: the fraction and the family of the
token `at_q(l, Q)`. -/
@[ext]
structure TokAnn (Fam : Type) where
  /-- the fraction -/
  q : ℚ
  /-- the family -/
  fam : Fam

namespace TokAnn

variable {𝔸 : Type} {Fam : Type}

instance instSMul [SMul (FinPerm 𝔸) Fam] : SMul (FinPerm 𝔸) (TokAnn Fam) where
  smul π a := ⟨a.q, π • a.fam⟩

@[simp] theorem smul_q [SMul (FinPerm 𝔸) Fam] (π : FinPerm 𝔸) (a : TokAnn Fam) :
    (π • a).q = a.q := rfl

@[simp] theorem smul_fam [SMul (FinPerm 𝔸) Fam] (π : FinPerm 𝔸) (a : TokAnn Fam) :
    (π • a).fam = π • a.fam := rfl

instance instNominal [Nominal 𝔸 Fam] : Nominal 𝔸 (TokAnn Fam) where
  one_smul a := TokAnn.ext rfl (one_smul _ a.fam)
  mul_smul π ρ a := TokAnn.ext rfl (mul_smul π ρ a.fam)
  exists_supports a := by
    obtain ⟨s, hs⟩ := Nominal.exists_supports (𝔸 := 𝔸) a.fam
    exact ⟨s, fun π hπ => TokAnn.ext rfl (hs π hπ)⟩

end TokAnn

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} {T : Ref.ThrModel (interp 𝔸 Fam) 𝒩} {app : Fam → Val 𝔸 → T.Fml}

/-! ## The assertions -/

variable (T) in
/-- The part of the calculus with the one cell `c` at `l`: no heap, no token, no obligation. -/
noncomputable def cellE (l : 𝔸) (c : ACell Fam) : LPart 𝔸 (StW 𝔸 Fam) T.Fml :=
  ((((emp : Heap 𝔸), FMap.single l c), emp), Obs.none)

variable (T) in
/-- `at_q(l, Q)`, as a set of parts of the calculus: one cell at `l` with the fraction `q` and
the family `Q`.  The start of the cell is not said. -/
def atE (q : ℚ) (l : 𝔸) (Q : Fam) : Set (LPart 𝔸 (StW 𝔸 Fam) T.Fml) :=
  {p | ∃ c : ACell Fam, c.q = q ∧ c.fam = Q ∧ p = cellE T l c}

variable (T app) in
/-- `Q(x)`, as a set of parts of the calculus: the meaning of the formula, with no obligation. -/
def famE (Q : Fam) (x : Val 𝔸) : Set (LPart 𝔸 (StW 𝔸 Fam) T.Fml) := liftP (T.sem (app Q x))

theorem smul_cellE (π : FinPerm 𝔸) (l : 𝔸) (c : ACell Fam) :
    π • cellE T l c = cellE T (π l) (π • c) := by
  simp only [cellE, Prod.smul_mk, FMap.smul_single]
  rfl

theorem atE_smul (π : FinPerm 𝔸) {q : ℚ} {l : 𝔸} {Q : Fam} {p : LPart 𝔸 (StW 𝔸 Fam) T.Fml}
    (hp : p ∈ atE T q l Q) : π • p ∈ atE T q (π l) (π • Q) := by
  obtain ⟨c, hq, hQ, rfl⟩ := hp
  exact ⟨π • c, hq, congrArg (π • ·) hQ, smul_cellE π l c⟩

end RAV.Atomic

end SSA.Designated
