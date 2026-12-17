module

public import Silmaril.SSA.BasePreservation.InlineModel.Selector.Defs
import Silmaril.Proofs.SSA.BasePreservation.InlineModel.Selector

/-! # A selector compatible with substitution, fresh binders and ordinary congruence

Original results for Neel Krishnaswami’s *ssa-v2*. See
`NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/inline-independence.md`. -/

public section
noncomputable section

namespace SSA.BasePreservation.InlineModel
open Nom Ref SSA.Std SepAlg BaseStructure BaseStructure.Standard Escape JointExits
open scoped Pointwise ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy}
  {γ : (model N).env Γ} {r : RTm (model N) Γ l .reg} {q z d : N}
local notation "Md" => model N

/-- Each selected allocation meets the total inline inversion test. -/
theorem Mark.exposes {t : RTm Md (Addr :: Γ) l .reg} (m : Mark q z d t γ)
    (v : Tm sig .pure Γ (sig.esrc .alloc)) : Exposes q z (.op SEOp.alloc v t) γ :=
  Proofs.Mark.exposes m v

/-- The selector respects finite permutations of names. -/
theorem Mark.move {t : RTm Md (Addr :: Γ) l .reg} (h : Mark q z d t γ) (π : FinPerm N) :
    Mark (π q) (π z) (π d) t (π • γ) :=
  Proofs.Mark.move h π

/-- Value substitution reindexes the test including its disabled reply. -/
theorem Mark.subst {t : RTm Md (Addr :: Γ) l .reg} (σ : Subst Γ Δ) (δ : (Md).env Δ) :
    Mark q z d (t.subst σ.lift) δ ↔ Mark q z d t ((Md).substEnv σ δ) :=
  Proofs.Mark.subst σ δ

/-- Changing the stoup continuation preserves selection. -/
theorem Mark.ssubst {t : RTm Md (Addr :: Γ) l .reg} (u : RTm Md Γ k (.lab l)) :
    Mark q z d (t.ssubst u.wk) γ ↔ Mark q z d t γ :=
  Proofs.Mark.ssubst u

/-- Moving a fresh binder across the allocation preserves selection. -/
theorem Mark.comm {t : RTm Md (Addr :: Addr :: Γ) l .reg} {y : N}
    (hy : y ∉ insert q (insert z (insert d (supp γ)))) :
    Mark q z d (.new (t.ren Ren.swap)) γ ↔ Mark q z d t (γ, y) :=
  Proofs.Mark.comm hy

/-- The unguarded post of allocation cannot type a selected tail if the frame omits d. -/
theorem Mark.no_cong {t : RTm Md (Addr :: Γ) l .reg} (h : Mark q z d t γ)
    {v : Tm sig .pure Γ (sig.esrc .alloc)} {e : Tm sig .pure Γ ((specs N).sp .alloc).G}
    {F : Assn Md Γ} {w : Heap N} (hw : w ∈ F.sat γ) (hd : d ∉ w.dom) {L : LTyR Md (Addr :: Γ) l} :
    ¬ TypReg L t ((((specs N).sp .alloc).postAt v e).star F.wk) :=
  Proofs.Mark.no_cong h hw hd

/-- Hits are equivariant. -/
theorem Keys.Hit.move {a : Keys Γ} {t : RTm Md (Addr :: Γ) l .reg} {γ : (Md).env Γ}
    (h : a.Hit t γ) (π : FinPerm N) : a.Hit t (π • γ) :=
  Proofs.Keys.Hit.move h π

/-- Equivariance makes the chosen address a legal ghost witness. -/
theorem Keys.destination_move (a : Keys Γ) (t : RTm Md (Addr :: Γ) l .reg)
    (γ : (Md).env Γ) (π : FinPerm N) :
    a.destination t (π • γ) = π (a.destination t γ) :=
  Proofs.Keys.destination_move a t γ π

end SSA.BasePreservation.InlineModel
