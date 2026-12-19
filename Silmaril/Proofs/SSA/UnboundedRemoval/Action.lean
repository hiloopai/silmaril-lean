module

public import Silmaril.Proofs.SSA.UnboundedRemoval.Cell
import Silmaril.SSA.ConcurrentSyntax.Thms

/-! # Arbitrary arguments and responses of a heap action -/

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

local notation "spec" => Specs.sp (specs 𝔸)
variable {f : SEOp} {a : Tm sig .pure Γ (sig.esrc f)} {e : Tm sig .pure Γ ((specs 𝔸).sp f).G}
  {r : CTm (thr 𝔸) (sig.etrg f :: Γ) k .reg}

theorem op_type (h : D (.reg .part L.wk r ((liftA T ((spec f).postAt a e)).star F.wk) ε)) :
    D (.reg .part L (.op f a r) ((liftA T ((spec f).preAt a e)).star F) Fx.none) := by
  have d := CDer.op (𝓔 := eff 𝔸) (Sg := specs 𝔸) (L := L) (F := F) (ε := ε) .part a e h
  exact .subEffectReg .part d (Fx.le_none _)

private theorem arg_sub (v : Tm sig .pure Γ (sig.esrc f)) :
    (CTm.op f (.var .z) (r.ren Ren.wk.lift)).subst₁ v = .op f v r := by
  simp only [CTm.subst₁, CTm.subst]
  rw [← CTm.subst_ofRen, CTm.subst_subst, ← Subst.lift_ofRen, ← Subst.lift_comp,
    Subst.wk_comp_cons, Subst.lift_id, ConcurrentSyntax.subst_id]
  simp only [Tm.subst, Subst.cons, Tm.up_pure]

private theorem arg_eq {v : Tm sig .pure Γ (sig.esrc f)}
    (hv : ∀ γ, (model 𝔸).val a γ = (model 𝔸).val v γ)
    (h : D (.reg .part L (.op f a r) F Fx.none)) (t : D (.reg .part L (.op f v r) F Fx.none)) :
    D (.eqReg true L (.op f a r) (.op f v r) F) := by
  have b := CDer.rewrite (b := true) (CTm.op f (.var .z) (r.ren Ren.wk.lift))
    (fun γ _ => hv γ) ((arg_sub (r := r) a).symm ▸ h) ((arg_sub (r := r) v).symm ▸ t)
  rwa [arg_sub, arg_sub] at b

theorem write_arg {a : Tm sig .pure Γ (sig.esrc SEOp.write)} {e : Tm sig .pure Γ .unit}
    {r : CTm T (.unit :: Γ) k .reg} (hd : PrecisePart Q)
    (h : D (.reg .part L.wk r ((liftA T ((spec SEOp.write).postAt a e)).star F.wk) ε)) :
    D (.eqReg true L (remove Q (.op SEOp.write a r)) (.op SEOp.write a (remove Q.wk r))
      (input Q ((spec SEOp.write).preAt a e) F)) := by
  let x : Tm sig .pure Γ (.base .loc) := .letpair a (.var (.s .z))
  let v : Tm sig .pure Γ (.base .val) := .letpair a (.var .z)
  have eq (γ : (model 𝔸).env Γ) : (model 𝔸).val a γ = (model 𝔸).val (.pair x v) γ := by
    simp only [x, v, Model.val, Model.var]
  have pre : (spec SEOp.write).preAt a e = (spec SEOp.write).preAt (.pair x v) e := by
    apply Assn.ext
    intro γ
    simp only [Spec.preAt, eq]
  have post : (spec SEOp.write).postAt a e = (spec SEOp.write).postAt (.pair x v) e := by
    apply Assn.ext
    intro γ
    simp only [Spec.postAt, eq]
  have pair := post ▸ h
  have middle := pair
  rw [write_postAt] at middle
  have c := write (x := x) (v := v) (F := F) hd middle
  have t := op_type (f := SEOp.write) pair
  rw [← pre] at t
  have j := arg_eq (f := SEOp.write) eq (op_type (f := SEOp.write) h) t
  have b := remove_type (Q := Q.wk (A := .unit)) (fun γ => hd γ.1) h
  rw [star_left_comm] at b
  have d := op_type (f := SEOp.write) (F := (liftA T Q).star F) (post ▸ b)
  rw [← pre] at d
  have m := arg_eq (f := SEOp.write) eq (op_type (f := SEOp.write) (F := (liftA T Q).star F) b) d
  rw [star_left_comm, pre, write_preAt] at m
  rw [pre, write_preAt] at j ⊢
  exact (remove_eq hd j).transReg (c.transReg m.symmReg)

theorem free_arg {r : CTm T (.unit :: Γ) k .reg} (hd : PrecisePart Q)
    (h : D (.reg .part L.wk r F.wk ε)) :
    D (.eqReg true L (remove Q (.op SEOp.free x r)) (.op SEOp.free x (remove Q.wk r))
      (input Q (ptAny x) F)) := by
  have e := unit_eq h
  have w : D (.eqReg true L.wk r (r.subst₁ .unit).wk
      ((liftA T ((spec SEOp.free).postAt x .unit)).star F.wk)) := by
    rwa [free_postAt, liftA_emp, emp_star]
  have a := CDer.congOp (L := L) (F := F) (f := SEOp.free) x .unit w
  have b := remove_eq (Q := Q.wk) (fun γ => hd γ.1) w
  rw [star_left_comm, ← remove_wk] at b
  have d := CDer.congOp (L := L) (F := (liftA T Q).star F) (f := SEOp.free) x .unit b
  rw [free_preAt] at a d
  rw [star_left_comm] at d
  exact (remove_eq hd a).transReg ((clear_remove hd (unit_sub h)).transReg d.symmReg)

private theorem forward {r : CTm T (.base .val :: Γ) k .reg}
    (h : D (.reg .part L.wk r ((liftA T ((spec SEOp.read).postAt x v)).star F.wk) ε)) :
    D (.eqReg true L (.op SEOp.read x r) (r.subst₁ v) ((liftA T (pt x v)).star F)) := by
  let σ := (Subst.id Γ).cons v
  have a := h.subst closed σ
  change D (.reg .part (L.wk.substS σ) (r.subst₁ v)
    (((liftA T ((spec SEOp.read).postAt x v)).star F.wk).substS σ) ε) at a
  rw [show L.wk.substS σ = L by rw [LTyR.substS_wk_cons, LTyR.substS_id]] at a
  have d : D (.reg .part L (r.subst₁ v) ((liftA T (pt x v)).star F) ε) := by
    apply CDer.conseq .part a
    rintro γ p ⟨q, g, ⟨hq, ht, ho⟩, hg, j⟩
    change p ∈ ((liftA T ((spec SEOp.read).postAt x v)).star F.wk).sat
      ((T).parts.substEnv ((Subst.id Γ).cons v) γ)
    rw [Model.substEnv_cons, Model.substEnv_id]
    exact ⟨q, g, ⟨⟨(T).val_eq v γ, hq⟩, ht, ho⟩, hg, j⟩
  have t := op_type (f := SEOp.read) h
  rw [read_preAt] at t
  exact .law' (.ax (.read x v r fun _ _ ⟨q, g, hq, _, j⟩ => ⟨q, g, hq, trivial, j⟩)) t d

theorem read_arg {r : CTm T (.base .val :: Γ) k .reg} (hd : PrecisePart Q)
    (h : D (.reg .part L.wk r ((liftA T ((spec SEOp.read).postAt x v)).star F.wk) ε)) :
    D (.eqReg true L (remove Q (.op SEOp.read x r)) (.op SEOp.read x (remove Q.wk r))
      (input Q (pt x v) F)) := by
  have a := remove_type (Q := Q.wk (A := sig.etrg SEOp.read)) (fun γ => hd γ.1) h
  rw [star_left_comm] at a
  have b := forward (L := L) (F := (liftA T Q).star F) a
  have eq : (remove Q.wk r).subst₁ v = remove Q (r.subst₁ v) := by
    simp only [remove, CTm.subst₁, CTm.subst, Assn.substS_wk, CTm.subst_wk,
      Assn.substS_wk_cons, Assn.substS_id]
  rw [eq, star_left_comm] at b
  exact (remove_eq hd (forward h)).transReg b.symmReg

end SSA.UnboundedRemoval.Proofs
