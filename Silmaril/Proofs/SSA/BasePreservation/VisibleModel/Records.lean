module

public import Silmaril.SSA.BasePreservation.VisibleModel.Defs

/-! # Both entry equations hold in the interpretation

Independent proofs for Neel Krishnaswami's original *ssa-v2* heap.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.BasePreservation.VisibleModel.Proofs
open Nom Ref SSA.Std SepAlg BaseStructure Standard Escape JointExits InlineModel IsolatedCell
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
variable {l j : sig.LTy}
  {L : LTyR (model N) Γ l} {M V : LTyR (model N) Γ j} {B : LTyR (model N) (A :: Γ) j}
  {t u : RTm (model N) Γ l (.lab j)}

theorem meet (h : Interpreted (.eqLab L t u M)) (g : Interpreted (.eqLab L t u V)) :
    Interpreted (.eqLab L t u (M.meet V)) := by
  intro k
  rw [LTyR.meet_star]
  exact RuleCorrespondence.label_meet_iff.mpr ⟨h k, g k⟩

private theorem read_wk (k : Keys Γ) (γ : (model N).env Γ) (x : (model N).ty A) :
    (k.wk (A := A)).read (N := N) (γ, x) = k.read γ := by
  simp only [Keys.wk, Keys.read, Tm.wk, Model.val_ren]
  rw [Model.renEnv_wk]

private theorem instrument_wk (k : Keys Γ) (s : RTm (model N) Γ l (.lab j)) :
    instrument (k.wk (A := A)) s.wk = (instrument k s).wk := by
  rw [wk_eq_subst, wk_eq_subst]
  apply instrument_subst
  rintro ⟨γ, x⟩
  rw [Model.substEnv_ofRen, Model.renEnv_wk, read_wk]

theorem ex (h : Interpreted (.eqLab L.wk t.wk u.wk B)) : Interpreted (.eqLab L t u B.ex) := by
  intro k
  have g := h k.wk
  have eq : (k.wk (A := A)).cells none = (k.cells (N := N) none).wk := by
    apply Assn.ext
    rintro ⟨γ, x⟩
    simp only [Keys.cells, Assn.wk, Assn.map]
    rw [read_wk]
  rw [instrument_wk, instrument_wk, eq, ← LTyR.wk_star] at g
  rw [LTyR.ex_star]
  exact RuleCorrespondence.label_ex_iff.mpr g

end SSA.BasePreservation.VisibleModel.Proofs
