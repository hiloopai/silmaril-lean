module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.OpLift.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqExample.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref
open _root_.SSA.Designated.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local macro "ok" : term => `(by decide)

theorem proof_freeExit_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Ref.CRule.NoDetRoA1)
      (.reg .part (lty7 (𝔸 := 𝔸)).wk freeExit mid7 (Fx.both Fx.detNb Fx.one)) := by
  unfold freeExit mid7 lty7 post7
  refine CDerOn.conseq ok .part (CDerOn.opL ok .part (f := SSA.Std.SEOpD16.free) _ .unit
    (F := Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅) ?_)
    (star_mono (liftA_mono (pt_entails_ptAny _ _)) (entails_refl _))
  refine CDerOn.exit (fun _ h => h) .part _ (Fx.le_refl _) fun γ q hq => ?_
  obtain ⟨p₁, p₂, h₁, h₂, hj⟩ := hq
  refine ⟨p₂, p₁, h₂, ⟨?_, h₁.2.1, h₁.2.2⟩, join_comm hj⟩
  lg_simp; rw [mem_isNum, Designated.SC.Std.val_var_z, val_numT]
  exact ⟨rfl, h₁.1⟩

theorem proof_readFree_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Ref.CRule.NoDetRoA1)
      (.reg .part (lty7 (𝔸 := 𝔸)).wk readFree mid7
        (Fx.both Fx.one (Fx.both Fx.detNb Fx.one))) := by
  unfold readFree freeExitV mid7 lty7 post7
  -- read, at the value `7`
  refine CDerOn.conseq ok .part (CDerOn.opL ok .part (f := SSA.Std.SEOpD16.read) _ (SSA.Std.numTD16 7)
    (F := Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅) ?_) (entails_of_eq (by rfl))
  -- free: `x ↦ 7` entails `x ↦ −`
  refine CDerOn.conseq ok .part (CDerOn.opL ok .part (f := SSA.Std.SEOpD16.free) _ .unit
    (F := (liftA (thr 𝔸) (isNum (.var .z) 7)).star (Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅)) ?_)
    (entails_frame (liftA _ (pt (.var (.s .z)) (SSA.Std.numTD16 7)))
      ((liftA (thr 𝔸) (isNum (.var .z) 7)).star (Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅))
      (liftA_mono (pt_entails_ptAny _ _))
      (by
        lg_simp; rw [read_postAt_num, liftA_star, pt_wk_num, obsA_wk, star_assoc]
        exact star_left_comm _ _ _)
      (by lg_simp; rw [free_preAt]))
  -- the exit
  refine CDerOn.conseq ok .part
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
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Ref.CRule.NoDetRoA1)
      (.reg .part lty7 prog3' (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)
        (Fx.both Fx.detNb (Fx.both Fx.detNb Fx.one))) := by
  unfold prog3'
  refine CDerOn.conseq ok .part (CDerOn.opL ok .part (f := SSA.Std.SEOpD16.alloc) _ .unit
    (F := Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eq (by rw [alloc_preAt, liftA_emp, emp_star]))
  lg_simp; rw [alloc_postAt_num, obsA_wk]
  exact proof_freeExit_der

theorem proof_exit7_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Ref.CRule.NoDetRoA1)
      (.reg .part lty7 exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) Fx.one) := by
  unfold exit7 lty7 post7
  refine CDerOn.exit (fun _ h => h) .part _ (Fx.le_refl _) fun γ q hq => ?_
  refine ⟨q, emp, hq, ⟨?_, rfl, rfl⟩, join_emp q⟩
  lg_simp; rw [mem_isNum, Designated.SC.Std.val_var_z, val_numT]
  exact ⟨rfl, rfl⟩

theorem proof_prog3_eq_noRo (b : Bool) :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Ref.CRule.NoDetRoA1)
      (.eqReg b lty7 prog3 exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) := by
  -- `alloc-free`
  refine CDerOn.transReg ok (r' := prog3') ?_
    (CDerOn.law ok (Ty := fun _ => False) (.ax (ax.allocFree (SSA.Std.numTD16 7) exit7)) (fun _ h => h.elim)
      proof_prog3'_der proof_exit7_der)
  -- under the `alloc`
  unfold prog3 prog3'
  refine CDerOn.eqConseq ok (CDerOn.congOpL ok (f := SSA.Std.SEOpD16.alloc) _ .unit
    (F := Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eq (by rw [alloc_preAt, liftA_emp, emp_star]))
  lg_simp; rw [alloc_postAt_num, obsA_wk]
  -- `read`: the precondition has `x ↦ 7`
  have hl : ax 𝔸 (lty7 (𝔸 := 𝔸)).wk readFree (freeExitV.subst₁ (SSA.Std.numTD16 7)) mid7 :=
    ax.read (.var .z) (SSA.Std.numTD16 7) freeExitV (star_mono (entails_refl _) fun _ _ _ => trivial)
  rw [freeExitV_subst] at hl
  exact CDerOn.law ok (Ty := fun _ => False) (.ax hl) (fun _ h => h.elim) proof_readFree_der
    proof_freeExit_der

end

end SC.Std

end SSA.Vff77e904
