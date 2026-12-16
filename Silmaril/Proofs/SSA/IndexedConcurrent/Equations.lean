module

public import Silmaril.SSA.IndexedConcurrent.Cases
public import Silmaril.SSA.IndexedConcurrent.Institution
import Silmaril.Proofs.SSA.IndexedConcurrent.Cases

/-!
# From equality of the denoted trees to the source equations
-/

public section

namespace Silmaril.Proofs.SSA.IndexedConcurrent

open _root_.SSA _root_.SSA.Ref _root_.SSA.Indexed
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

variable {Γ : Ctx S} {l k : S.LTy}

theorem RControl.cases_eta {n : Nat} (f : Form d n) (A : Fin n → S.Ty)
    (v : Expr d S .pure Γ (sum.fold A)) (r : RControl d I (sum.fold A :: Γ) l .reg) :
    (RControl.cases f A v (fun i => r.subst (Subst.wk.cons (Iter.inj A i (.var .z))))).den =
      (r.subst ((Subst.id Γ).cons v.expand)).den := by
  funext γ
  obtain ⟨i, z, h⟩ := dataAt_cover A (I.val v.expand γ)
  rw [SSA.Indexed.RControl.den_cases f A v _ i γ z h.symm, RControl.den_subst, RControl.den_subst,
    I.substEnv_cons, I.substEnv_cons, I.substEnv_id, I.substEnv_wk, val_inj, I.val_var, ← h]
  rfl

theorem RJudgment.eqReg_iff_of_den (E : EffAlg I)
    (L : LTyR I Γ l) (x y : RControl d I Γ l .reg) (P : Assn I Γ) (h : x.den = y.den) :
    (RJudgment.eqReg (𝓔 := E) L x y P).Holds ↔ ValidReg .part L x.expand P Fx.none := by
  rw [RJudgment.holds_iff]
  change EqReg L x.expand y.expand P ↔ _
  have hd : x.expand.den = y.expand.den := h
  refine ⟨fun e => e.1, fun hx => ⟨hx, ?_, AgreeReg.of_eq (congrFun hd) P⟩⟩
  unfold ValidReg at hx ⊢
  rw [← hd]
  exact hx

theorem RJudgment.eqLab_iff_of_den (E : EffAlg I)
    (L : LTyR I Γ l) (x y : RControl d I Γ l (.lab k)) (K : LTyR I Γ k) (h : x.den = y.den) :
    (RJudgment.eqLab (𝓔 := E) L x y K).Holds ↔ ValidLab .part L x.expand (K.set Fx.none) := by
  rw [RJudgment.holds_iff]
  change EqLab L x.expand y.expand K ↔ _
  have hd : x.expand.den = y.expand.den := h
  refine ⟨fun e => e.1, fun hx => ⟨hx, ?_, AgreeLab.of_eq (congrFun hd) K⟩⟩
  unfold ValidLab at hx ⊢
  rw [← hd]
  exact hx

theorem CControl.cases_eta {n : Nat} (f : Form d n) (A : Fin n → S.Ty)
    (v : Expr d S .pure Γ (sum.fold A)) (r : CControl d T (sum.fold A :: Γ) l .reg) :
    (CControl.cases f A v (fun i => r.subst (Subst.wk.cons (Iter.inj A i (.var .z))))).den =
      (r.subst ((Subst.id Γ).cons v.expand)).den := by
  funext γ
  obtain ⟨i, z, h⟩ := dataAt_cover A (I.val v.expand γ)
  rw [SSA.Indexed.CControl.den_cases f A v _ i γ z h.symm, CControl.den_subst, CControl.den_subst,
    I.substEnv_cons, I.substEnv_cons, I.substEnv_id, I.substEnv_wk, val_inj, I.val_var, ← h]
  rfl

end Silmaril.Proofs.SSA.IndexedConcurrent
