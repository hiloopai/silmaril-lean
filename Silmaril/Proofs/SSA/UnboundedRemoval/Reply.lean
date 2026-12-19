module

public import Silmaril.Proofs.SSA.UnboundedRemoval.Write
import Silmaril.SSA.ConcurrentSyntax.Thms

/-! # Keep the primitive response binder -/

public section
noncomputable section

namespace SSA.UnboundedRemoval.Proofs

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
local notation "T" => thr 𝔸
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {ε : Fx}

variable {x : Tm sig .pure Γ (.base .loc)}
  {v : Tm sig .pure Γ (.base .val)}

theorem eta {A : sig.Ty} (r : CTm T (A :: Γ) k .reg) :
    (r.ren (Ren.wk (A := A)).lift).subst₁ (.var .z) = r := by
  rw [CTm.subst₁, ← CTm.subst_ofRen, CTm.subst_subst, ← Subst.lift_ofRen,
    Subst.lift_comp_cons, Subst.comp_id]
  have eq : (Subst.ofRen (Ren.wk (A := A) (Γ := Γ))).cons (.var .z) = Subst.id (A :: Γ) := by
    funext B i
    cases i <;> rfl
  rw [eq, ConcurrentSyntax.subst_id]

theorem sub_wk {A B : sig.Ty} (r : CTm T (A :: Γ) k .reg) (e : Tm sig .pure Γ A) :
    (r.ren (Ren.wk (A := B)).lift).subst₁ e.wk = (r.subst₁ e).wk := by
  rw [CTm.wk_eq_subst, CTm.subst_subst₁, ← CTm.subst_ofRen, ← Subst.lift_ofRen,
    Tm.subst_ofRen]

variable {r : CTm (thr 𝔸) (.unit :: Γ) k .reg}

theorem unit_sub (h : D (.reg .part L.wk r F.wk ε)) :
    D (.reg .part L (r.subst₁ .unit) F ε) := by
  have a := h.subst closed ((Subst.id Γ).cons .unit)
  change D (.reg .part (L.wk.substS _) (r.subst₁ .unit) (F.wk.substS _) ε) at a
  rwa [LTyR.substS_wk_cons, Assn.substS_wk_cons, LTyR.substS_id, Assn.substS_id] at a

theorem unit_eq (h : D (.reg .part L.wk r F.wk ε)) :
    D (.eqReg true L.wk r (r.subst₁ .unit).wk F.wk) := by
  have t := (unit_sub h).wk_reg closed .unit
  have a := CDer.rewrite (b := true) (v := .var .z) (w := Tm.unit.wk) (r.ren Ren.wk.lift)
    (fun _ _ => rfl) ((eta r).symm ▸ h) ((sub_wk r .unit).symm ▸ t)
  rwa [eta, sub_wk] at a

theorem write (hd : PrecisePart Q)
    (h : D (.reg .part L.wk r ((liftA T (pt x v)).star F).wk ε)) :
    D (.eqReg true L (remove Q (.op SEOp.write (.pair x v) r))
      (.op SEOp.write (.pair x v) (remove Q.wk r)) (input Q (ptAny x) F)) := by
  have e := unit_eq h
  have w : D (.eqReg true L.wk r (r.subst₁ .unit).wk
      ((liftA T (((specs 𝔸).sp SEOp.write).postAt (.pair x v) .unit)).star F.wk)) := by
    rw [write_postAt]
    exact e
  have a := CDer.congOp (L := L) (F := F) (f := SEOp.write) (.pair x v) .unit w
  have b := remove_eq (Q := Q.wk) (fun γ => hd γ.1) w
  rw [star_left_comm, ← remove_wk] at b
  have d := CDer.congOp (L := L) (F := (liftA T Q).star F) (f := SEOp.write) (.pair x v) .unit b
  rw [write_preAt] at a d
  rw [star_left_comm] at d
  exact (remove_eq hd a).transReg ((put_remove hd (unit_sub h)).transReg d.symmReg)

end SSA.UnboundedRemoval.Proofs
