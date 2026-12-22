module

public import Silmaril.SSA.BorrowedCell.Defs
public import Silmaril.SSA.RuleCorrespondence.Derived

/-! # Observing the operand of a write

Independent proofs about Neel Krishnaswami's SSA-v2 base label equations,
§4.11. Based on the Silmaril contributors' heap rules, argument recovery
and witness elimination. Developed with OpenAI Codex.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/borrowed-cell.md`. -/

@[expose] public noncomputable section

namespace SSA.BorrowedCell.Proofs

open Ref SSA.Std Nom SepAlg RuleCorrespondence HeapTypicality BaseRuleRepair
open WitnessViews (Reads look)
open RecordSaturation (hidden)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A B Y : sig.Ty} {l : sig.LTy}

local notation "D" => Der (baseSpecs N) (effects N)
local notation "I" => model N

section

open BaseStructure

abbrev arr (Q : Assn I (A :: Γ)) := LTyR.arr A Q .none

def skip (P : Assn I (A :: Γ)) (B : sig.Ty) :=
  P.map (fun δ : (model N).env (A :: B :: Γ) => (δ.1.1, δ.2)) (fun _ _ => rfl)

def insert (P : Assn I (Operand :: A :: Γ)) (B : sig.Ty) :=
  P.map (fun δ : (model N).env (Operand :: A :: B :: Γ) => ((δ.1.1.1, δ.1.2), δ.2)) (fun _ _ => rfl)

def cont (r : RTm I Γ l .reg) : RTm I (Operand :: Γ) l .reg :=
  .op .write (.var .z) r.wk.wk

def run (R : Assn I (Operand :: Γ)) (r : RTm I Γ l .reg) :=
  RTm.slet (.lam (cont r)) (look R)

abbrev jump (x : Var Γ A) : RTm I Γ (.arr A) .reg := .app .stoup (.var x)

def edit (R : Assn I (Operand :: A :: Γ)) : RTm I Γ (.arr A) (.lab (.arr A)) :=
  .lam (run R (jump .z))

variable {Δ : Ctx sig}
theorem run_subst (R : Assn I (Operand :: Γ)) (r : RTm I Γ l .reg) (σ : Subst Γ Δ) :
    (run R r).subst σ = run (R.substS σ.lift) (r.subst σ) := by
  change RTm.slet («I» := model N) (.lam (.op .write _ (r.wk.wk.subst σ.lift.lift)))
    (.observe Operand (R.substS σ.lift) (.app .stoup _)) = _
  rw [subst_wk, subst_wk]
  simp only [Tm.subst, Tm.up_pure]
  rfl

theorem run_wk (R : Assn I (Operand :: Γ)) (r : RTm I Γ l .reg) :
    (run R r).wk (A := B) = run (skip R B) r.wk := by
  rw [wk_eq_subst, run_subst, ← wk_eq_subst]
  congr 1
  apply Assn.ext
  rintro ⟨⟨γ, b⟩, p⟩
  change R.sat ((model N).substEnv (Subst.ofRen Ren.wk).lift ((γ, b), p)) = _
  rw [Model.substEnv_lift, Model.substEnv_ofRen, Model.renEnv_wk]
  rfl

theorem edit_wk (R : Assn I (Operand :: A :: Γ)) :
    (edit R).wk (A := B) = edit (insert R B) := by
  rw [wk_eq_subst]
  change RTm.lam ((run R (jump .z)).subst (Subst.ofRen Ren.wk).lift) = _
  rw [run_subst]
  have he : R.substS ((Subst.ofRen (Ren.wk (A := B))).lift.lift) = insert R B := by
    apply Assn.ext
    rintro ⟨⟨⟨γ, b⟩, a⟩, p⟩
    change R.sat ((model N).substEnv (Subst.ofRen Ren.wk).lift.lift (((γ, b), a), p)) = _
    rw [Model.substEnv_lift, Model.substEnv_lift, Model.substEnv_ofRen, Model.renEnv_wk]
    rfl
  rw [he]
  change RTm.lam (run (insert R B) (.app .stoup (Tm.subst _ (.var .z)))) = _
  simp only [Tm.subst, Tm.up_pure]
  rfl

theorem edit_inline (R S : Assn I (Operand :: A :: Γ)) :
    (edit R).ssubst (edit S) = .lam (run R (.app (edit S).wk (.var .z))) := by
  change RTm.lam («I» := model N) (.slet (.lam (.op .write (.var .z)
      ((jump (N := N) (Γ := A :: Γ) .z).wk.wk.ssubst (edit S).wk.wk.wk))) (look R)) = _
  rw [← ssubst_wk, ← ssubst_wk]
  rfl

theorem cont_beta (r : RTm I Γ l .reg) (v : Tm sig .pure Γ Operand) :
    (cont r).subst₁ v = .op .write v r.wk := by
  have eq : (r.wk (A := Operand)).subst₁ v = r := by
    unfold RTm.subst₁
    rw [wk_eq_subst, subst_subst]
    have e : (Subst.ofRen Ren.wk).comp ((Subst.id Γ).cons v) = Subst.id Γ := by
      funext T x
      change (Tm.var (.s x) : Tm sig .pure (Operand :: Γ) T).subst ((Subst.id Γ).cons v) = _
      simp only [Tm.subst, Tm.up_pure]
      rfl
    rw [e, subst_identity]
  change RTm.op («I» := model N) .write (Tm.subst ((Subst.id Γ).cons v) (.var .z)) (r.wk.wk.subst _) = _
  rw [subst_wk, show r.wk.subst ((Subst.id Γ).cons v) = r from eq]
  simp only [Tm.subst, Tm.up_pure]
  rfl

theorem look_wk (R : Assn I (Operand :: Γ)) :
    (look R).wk (A := B) = look (skip R B) := by
  have h : R.ren (Ren.wk (A := B)).lift = skip R B := by
    apply Assn.ext
    rintro ⟨⟨γ, b⟩, a⟩
    change R.sat ((model N).renEnv Ren.wk.lift ((γ, b), a)) = R.sat (γ, a)
    rw [Model.renEnv_lift, Model.renEnv_wk]
  exact congrArg look h

end

/-! ## Typing and evaluating the functional observation -/

section

-- Adapt WitnessViews' functional observation to the typed region table.
-- The observation preserves the whole input.
variable {P : Assn (model N) Γ} {R T : Assn (model N) (Operand :: Γ)}

theorem observe_at (f : Reads R) (v : Tm sig .pure Γ Operand)
    (hq : P.Entails (R.subst v)) (ht : P.Entails (T.subst v)) :
    D (.reg .part (arr T) (look R) P Fx.none) ∧
      D (.eqReg (arr T) (look R) (.app .stoup v) P) := by
  let K := LTyR.arr («I» := model N) Operand (Assn.eqTop v) .one
  let r : RTm I (Operand :: Γ) (.arr Operand) .reg := jump .z
  have body : D (.reg .part K.wk r (((R.subst v).star .emp).wk.and (Assn.eqTop v)) Fx.one) := by
    refine .conseq (.app .stoup (.var .z) (Fx.one_le _)) ?_
    rintro ⟨γ, a⟩ w ⟨_, eq⟩
    change (model N).val (.var .z) (γ, a) = (model N).val v γ
    rw [Model.val_var]
    exact eq
  have rd : D (.reg .part K (look R) P (Fx.one.both .one)) :=
    .conseq (.observe v f body) (fun γ w h => ⟨w, emp, hq γ h, rfl, join_emp w⟩)
  have c := Der.roInv rd ⟨trivial, trivial⟩ P .emp Fx.none
  have b : ((Assn.eqTop v).and P.wk |>.star Assn.emp.wk).Entails T := by
    rintro ⟨γ, a⟩ w ⟨w', _, ⟨eq, hp⟩, rfl, j⟩
    have e := join_cancel j (join_emp w)
    subst w'
    change a = (model N).val v γ at eq
    subst a
    exact ht γ hp
  have h : D (.reg .part (arr T) (look R) P Fx.none) :=
    .subEffectReg (.narrowReg (.conseq c (fun _ w p => ⟨w, emp, ⟨p, p⟩, rfl, join_emp w⟩))
      (.arr b ⟨And.right, And.right, And.right⟩)) (Fx.le_none _)
  have j : D (.reg .part (arr T) (.app .stoup v) P Fx.none) :=
    .conseq (.app .stoup v (Fx.le_refl _)) ht
  have eq : r.subst₁ v = .app .stoup v := by
    change RTm.app .stoup (Tm.subst ((Subst.id Γ).cons v) (.var .z)) = _
    simp only [Tm.subst, Tm.up_pure]
    rfl
  exact ⟨h, eq ▸ Der.observeLaw v r f
    (fun γ w p => ⟨w, emp, hq γ p, trivial, join_emp w⟩) h (eq.symm ▸ j)⟩

theorem observe_type (f : Reads R) (cover : P.Entails (R.and T).ex) :
    D (.reg .part (arr T) (look R) P Fx.none) := by
  apply Der.conseq _ cover
  apply Der.exReg
  rw [look_wk]
  have term (Q : Assn I (Operand :: Γ)) : Q.Entails ((skip Q Operand).subst (.var .z)) := by
    rintro ⟨γ, x⟩ w hx
    change w ∈ Q.sat (γ, (model N).val (.var .z) (γ, x))
    rw [Model.val_var]
    exact hx
  exact (observe_at (R := skip R Operand) (T := skip T Operand) (P := R.and T)
    (fun δ => f δ.1) (.var .z)
    (fun δ _ p => term R δ p.1) (fun δ _ p => term T δ p.2)).1

end

end SSA.BorrowedCell.Proofs
