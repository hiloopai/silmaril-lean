module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.OpLift.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/EqExample.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (SEOpD16 numTD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_freeExit_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRule.NoDetRoA1)
      (.reg .part (lty7 (𝔸 := 𝔸)).wk freeExit mid7 (Fx.both Fx.detNb Fx.one)) := by
  unfold freeExit mid7 lty7 post7
  refine CDerOn.conseq (by decide) .part (CDerOn.opL (by decide) .part (f := SEOpD16.free) _ .unit
    (F := Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅) ?_)
    (star_mono (liftA_mono (pt_entails_ptAny _ _)) (entails_refl _))
  refine CDerOn.exit (fun _ h => h) .part _ (Fx.le_refl _) fun γ q hq => ?_
  obtain ⟨p₁, p₂, h₁, h₂, hj⟩ := hq
  refine ⟨p₂, p₁, h₂, ⟨?_, h₁.2.1, h₁.2.2⟩, join_comm hj⟩
  dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]; rw [mem_isNum, Designated.SC.Std.val_var_z, val_numT]
  exact ⟨rfl, h₁.1⟩

theorem proof_readFree_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRule.NoDetRoA1)
      (.reg .part (lty7 (𝔸 := 𝔸)).wk readFree mid7
        (Fx.both Fx.one (Fx.both Fx.detNb Fx.one))) := by
  unfold readFree freeExitV mid7 lty7 post7
  refine CDerOn.conseq (by decide) .part (CDerOn.opL (by decide) .part (f := SEOpD16.read) _ (numTD16 7)
    (F := Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅) ?_) (entails_of_eq (by rfl))
  refine CDerOn.conseq (by decide) .part (CDerOn.opL (by decide) .part (f := SEOpD16.free) _ .unit
    (F := (liftA (thr 𝔸) (isNum (.var .z) 7)).star (Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅)) ?_)
    (entails_frame (liftA _ (pt (.var (.s .z)) (numTD16 7)))
      ((liftA (thr 𝔸) (isNum (.var .z) 7)).star (Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅))
      (liftA_mono (pt_entails_ptAny _ _))
      (by
        dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]; rw [read_postAt_num, liftA_star, pt_wk_num, obsA_wk, star_assoc]
        exact star_left_comm _ _ _)
      (by dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]; rw [free_preAt]; rfl))
  refine CDerOn.conseq (by decide) .part
    (P := (Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅).star (liftA (thr 𝔸) (isNum (.var (.s .z)) 7)))
    (CDerOn.exit (fun _ h => h) .part _ (Fx.le_refl _) fun γ q hq => ?_)
    (entails_of_eq (by
      rw [free_postAt, liftA_emp, emp_star, wk_star, liftA_wk, isNum_wk, obsA_wk]
      exact star_comm _ _))
  obtain ⟨p₁, p₂, h₁, ⟨h2, h3, h4⟩, hj⟩ := hq
  refine ⟨p₁, p₂, h₁, ⟨?_, h3, h4⟩, hj⟩
  rw [mem_isNum] at h2 ⊢
  rw [Designated.SC.Std.val_var_z]
  exact h2

theorem proof_prog3'_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRule.NoDetRoA1)
      (.reg .part lty7 prog3' (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)
        (Fx.both Fx.detNb (Fx.both Fx.detNb Fx.one))) := by
  unfold prog3'
  refine CDerOn.conseq (by decide) .part (CDerOn.opL (by decide) .part (f := SEOpD16.alloc) _ .unit
    (F := Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eq (by rw [alloc_preAt, liftA_emp, emp_star]))
  dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]; rw [alloc_postAt_num, obsA_wk]
  exact proof_freeExit_der

theorem proof_exit7_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRule.NoDetRoA1)
      (.reg .part lty7 exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) Fx.one) := by
  unfold exit7 lty7 post7
  refine CDerOn.exit (fun _ h => h) .part _ (Fx.le_refl _) fun γ q hq => ?_
  refine ⟨q, emp, hq, ⟨?_, rfl, rfl⟩, join_emp q⟩
  dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]; rw [mem_isNum, Designated.SC.Std.val_var_z, val_numT]
  exact ⟨rfl, rfl⟩

theorem proof_prog3_eq_noRo (b : Bool) :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRule.NoDetRoA1)
      (.eqReg b lty7 prog3 exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) := by
  refine CDerOn.transReg (by decide) (r' := prog3') ?_
    (CDerOn.law (by decide) (Ty := fun _ => False) (.ax (ax.allocFree (numTD16 7) exit7)) (fun _ h => h.elim)
      proof_prog3'_der proof_exit7_der)
  unfold prog3 prog3'
  refine CDerOn.eqConseq (by decide) (CDerOn.congOpL (by decide) (f := SEOpD16.alloc) _ .unit
    (F := Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eq (by rw [alloc_preAt, liftA_emp, emp_star]))
  dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]; rw [alloc_postAt_num, obsA_wk]
  have hl : ax 𝔸 (lty7 (𝔸 := 𝔸)).wk readFree (freeExitV.subst₁ (numTD16 7)) mid7 :=
    ax.read (.var .z) (numTD16 7) freeExitV (star_mono (entails_refl _) fun _ _ _ => trivial)
  rw [freeExitV_subst] at hl
  exact CDerOn.law (by decide) (Ty := fun _ => False) (.ax hl) (fun _ h => h.elim) proof_readFree_der
    proof_freeExit_der

end

end SSA.V029ee33c.SC.Std
