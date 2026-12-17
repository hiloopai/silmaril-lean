module
public import Silmaril.SSA.BasePreservation.InlineModel.Thms
public import Silmaril.SSA.RuleCorrespondence.Labels

/-! # Record equations in the interpretation that refutes weakening

Independent results for Neel Krishnaswami's *ssa-v2*, base theory §1.9.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/current.md`.
-/

public section

namespace SSA.RecordObstruction.Inline.Proofs
open Ref SSA.Std BasePreservation BasePreservation.InlineModel Escape
variable {N : Type} [DecidableEq N] [Infinite N]
  {Γ : Ctx sig} {A : sig.Ty} {l k : sig.LTy} {L : LTyR (model N) Γ l}
  {K M : LTyR (model N) Γ k} {B : LTyR (model N) (A :: Γ) k}
  {t u : RTm (model N) Γ l (.lab k)}

private theorem reads (a : Keys Γ) (γ : (model N).env Γ) (x : (model N).ty A) :
    a.wk.read (N := N) (γ, x) = a.read γ := by
  simp only [Keys.read, Keys.wk, Tm.wk, Model.val_ren]
  rw [Model.renEnv_wk]

private theorem frame (a : Keys Γ) :
    (a.wk (A := A)).cells (N := N) none = (a.cells none).wk := by
  apply Assn.ext
  rintro ⟨γ, x⟩
  change (a.wk.cells none).sat (γ, x) = (a.cells none).sat γ
  simp only [Keys.cells]
  rw [reads]

private theorem transport (a : Keys Γ) (v : RTm (model N) Γ l (.lab k)) :
    instrument (a.wk (A := A)) v.wk = (instrument a v).wk := by
  have h : a.Rel (N := N) (Subst.ofRen (Ren.wk (A := A))) a.wk := by
    rintro ⟨γ, x⟩
    change _ = a.read ((model N).substEnv Subst.wk (γ, x))
    rw [Model.substEnv_wk, reads]
  simpa only [BaseStructure.subst_ofRen, RTm.wk] using instrument_subst v h

theorem hide_iff :
    Interpreted (.eqLab L t u B.ex) ↔ ∀ a : Keys Γ,
      EqLab (L.wk.star (a.wk.cells none)) (instrument a.wk t.wk)
        (instrument a.wk u.wk) (B.star (a.wk.cells none)) := by
  simp only [Interpreted, LTyR.ex_star, RuleCorrespondence.label_ex_iff, transport,
    frame, LTyR.wk_star]

end SSA.RecordObstruction.Inline.Proofs
