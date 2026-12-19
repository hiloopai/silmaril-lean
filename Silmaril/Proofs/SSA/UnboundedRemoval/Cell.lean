module

public import Silmaril.Proofs.SSA.UnboundedRemoval.Reply

/-! # Removing the temporary cell before or after the unbounded exhale -/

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

variable {s t : CTm (thr 𝔸) Γ k .reg} {x : Tm sig .pure Γ (.base .loc)}
  {v : Tm sig .pure Γ (.base .val)}

local notation "I" => model 𝔸
variable {u : Tm sig .pure Γ .unit} {r r' : CTm (thr 𝔸) (sig.etrg SEOp.ch :: Γ) k .reg}

abbrev clear (x : Tm sig .pure Γ (.base .loc)) (s : CTm T Γ k .reg) : CTm T Γ k .reg :=
  .op SEOp.free x s.wk

theorem cell_wk {A : sig.Ty} : (ptAny (𝔸 := 𝔸) x).wk (A := A) = ptAny x.wk := by
  rw [Assn.wk_eq_ren, ← Assn.substS_ofRen, ptAny_substS, Tm.subst_ofRen]

theorem forget_value : ((liftA T (pt x v)).star F).Entails ((liftA T (ptAny x)).star F) :=
  fun _ _ ⟨p, q, ⟨h, ht, ho⟩, hq, j⟩ => ⟨p, q, ⟨⟨_, h⟩, ht, ho⟩, hq, j⟩

theorem clear_type {μ : Mode} (h : D (.reg μ L s F ε)) :
    D (.reg μ L (clear x s) ((liftA T (ptAny x)).star F) Fx.none) := by
  have w : D (.reg μ L.wk s.wk
      ((liftA T (((specs 𝔸).sp SEOp.free).postAt x .unit)).star F.wk) ε) := by
    rw [free_postAt, liftA_emp, emp_star]
    exact h.wk_reg closed .unit
  have a := CDer.op (𝓔 := eff 𝔸) (Sg := specs 𝔸) (L := L) (F := F) (ε := ε)
    (f := SEOp.free) μ x .unit w
  rw [free_preAt] at a
  exact .subEffectReg μ a (Fx.le_none _)

theorem clear_wk {A : sig.Ty} : (clear x s).wk (A := A) = clear x.wk s.wk := by
  change CTm.op SEOp.free x.wk (s.wk.ren Ren.wk.lift) = _
  rw [wk_lift]

theorem erase_write (h : D (.reg .part L s F ε)) :
    D (.eqReg true L (put x v (clear x s)) (clear x s) ((liftA T (ptAny x)).star F)) := by
  have d := clear_type (x := x) h
  have a := put_type (v := v) (CDer.conseq .part d forget_value)
  have law := Std.ax.writeFree (𝔸 := 𝔸) (L := L) (P := (liftA T (ptAny x)).star F) x v s
  change ax 𝔸 L (.op SEOp.write _ (clear x.wk s.wk)) _ _ at law
  rw [← clear_wk] at law
  exact CDer.law' (.ax law) a d

theorem shift {A E : sig.Ty} (t : CTm T (A :: Γ) k .reg) :
    (t.wk (A := E)).ren Ren.swap = t.ren Ren.wk.lift := by
  rw [CTm.wk, CTm.ren_ren]
  congr 1
  funext C i
  cases i <;> rfl

theorem remove_swap {U : Assn I Γ} (hd : PrecisePart Q) (hu : PrecisePart U)
    (h : D (.reg .part L s F ε)) :
    D (.eqReg true L (remove Q (remove U s)) (remove U (remove Q s)) (input Q U F)) := by
  have a := remove_type hd (remove_type hu h)
  have b := remove_type hu (remove_type hd h)
  rw [star_left_comm] at b
  have m := CLaw.exhaleExhale (𝓔 := eff 𝔸) (Ax := ax 𝔸) (Ty := D) (b := true)
    (L := L) (R := input Q U F) (s.wk.wk) hd hu
  rw [shift, wk_lift, lift_pred, lift_pred] at m
  rw [remove, remove_wk] at a b
  have e := CDer.law' m a b
  unfold remove
  change D (.eqReg true L (.exhale .unit Q.wk (remove U s).wk)
    (.exhale .unit U.wk (remove Q s).wk) _)
  rw [remove_wk, remove_wk]
  exact e

theorem cell_precise : PrecisePart (ptAny (𝔸 := 𝔸) x) := by
  intro γ
  rw [fam_ptAny_wk]
  exact ptAnyF_determinate _

theorem clear_as_remove (h : D (.reg .part L s F ε)) :
    D (.eqReg true L (clear x s) (remove (ptAny x) s) ((liftA T (ptAny x)).star F)) :=
  .law' (.ax (.freeExhale x s.wk)) (clear_type h) (remove_type cell_precise h)

theorem clear_remove (hd : PrecisePart Q) (h : D (.reg .part L s F ε)) :
    D (.eqReg true L (remove Q (clear x s)) (clear x (remove Q s)) (input Q (ptAny x) F)) := by
  have e := clear_as_remove (x := x) (remove_type hd h)
  rw [star_left_comm] at e
  exact (remove_eq hd (clear_as_remove h)).transReg ((remove_swap hd cell_precise h).transReg e.symmReg)

theorem ch_pre : ((specs 𝔸).sp SEOp.ch).preAt u .unit = .emp := rfl

theorem ch_post : ((specs 𝔸).sp SEOp.ch).postAt u .unit = .emp := rfl

theorem ch_type {μ : Mode} (h : D (.reg μ L.wk r F.wk ε)) :
    D (.reg μ L (.op SEOp.ch u r) F Fx.none) := by
  have w : D (.reg μ L.wk r
      ((liftA T (((specs 𝔸).sp SEOp.ch).postAt u .unit)).star F.wk) ε) := by
    rwa [ch_post, liftA_emp, emp_star]
  have a := CDer.op (𝓔 := eff 𝔸) (Sg := specs 𝔸) (L := L) (F := F) (ε := ε)
    (f := SEOp.ch) μ u .unit w
  rw [ch_pre, liftA_emp, emp_star] at a
  exact .subEffectReg μ a (Fx.le_none _)

theorem ch_eq (h : D (.eqReg true L.wk r r' F.wk)) :
    D (.eqReg true L (.op SEOp.ch u r) (.op SEOp.ch u r') F) := by
  have w : D (.eqReg true L.wk r r'
      ((liftA T (((specs 𝔸).sp SEOp.ch).postAt u .unit)).star F.wk)) := by
    rwa [ch_post, liftA_emp, emp_star]
  have a := CDer.congOp (L := L) (F := F) (f := SEOp.ch) u .unit w
  rwa [ch_pre, liftA_emp, emp_star] at a

theorem clear_choice (h : D (.reg .part L.wk r F.wk ε)) :
    D (.eqReg true L (.op SEOp.ch u (clear x.wk r)) (clear x (.op SEOp.ch u r))
      ((liftA T (ptAny x)).star F)) := by
  have a := clear_type (x := x.wk) h
  rw [← cell_wk] at a
  have m := Std.ax.commute (𝔸 := 𝔸) (L := L) (P := (liftA T (ptAny x)).star F)
    SEOp.ch SEOp.free u x .unit .unit r.wk (by
      rw [ch_pre, free_preAt, emp_star]
      exact fun _ _ ⟨p, q, hp, _, j⟩ => ⟨p, q, hp, trivial, j⟩)
  rw [shift] at m
  exact CDer.law' (.ax m) (ch_type (F := (liftA T (ptAny x)).star F) a) (clear_type (ch_type h))

end SSA.UnboundedRemoval.Proofs
