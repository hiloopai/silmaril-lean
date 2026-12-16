module

public import Silmaril.SSA.Krishnaswami.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.EqAx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqExample.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Each rule that is used is a rule that is not `eq-effect`, `det` or `fix-unif`. -/
local macro "ok" : term => `(by decide)

theorem proof_freeExit_derRev :
    CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) CRuleRev.NoDet
      (.reg .part (lty7 (𝔸 := 𝔸)).wk freeExit mid7 (Fx.both Fx.detNb Fx.one)) := by
  unfold freeExit mid7 lty7 post7
  refine CDerOnRev.conseq ok .part (CDerOnRev.op ok .part (f := SEOp.free) (.var .z) .unit
    (F := Ref.obsA (thr 𝔸) _ ⊤ ∅) ?_)
    (star_mono (liftA_mono (pt_entails_ptAny _ _)) (entails_refl _))
  refine CDerOnRev.exit (fun _ h => h) .part (numT 7) (Fx.le_refl _) fun γ q hq => ?_
  obtain ⟨p₁, p₂, h₁, h₂, hj⟩ := hq
  refine ⟨p₂, p₁, h₂, ⟨?_, h₁.2.1, h₁.2.2⟩, join_comm hj⟩
  rw [mem_isNum, val_var_z, val_numT]
  exact ⟨rfl, h₁.1⟩

theorem proof_readFree_derRev :
    CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) CRuleRev.NoDet
      (.reg .part (lty7 (𝔸 := 𝔸)).wk readFree mid7
        (Fx.both Fx.one (Fx.both Fx.detNb Fx.one))) := by
  unfold readFree freeExitV mid7 lty7 post7
  -- read, at the value `7`
  refine CDerOnRev.conseq ok .part (CDerOnRev.op ok .part (f := SEOp.read) (.var .z) (numT 7)
    (F := Ref.obsA (thr 𝔸) _ ⊤ ∅) ?_) (entails_of_eq (by rfl))
  -- free: `x ↦ 7` entails `x ↦ −`
  refine CDerOnRev.conseq ok .part (CDerOnRev.op ok .part (f := SEOp.free) (.var (.s .z)) .unit
    (F := (liftA (thr 𝔸) (isNum (.var .z) 7)).star (Ref.obsA (thr 𝔸) _ ⊤ ∅)) ?_)
    (entails_frame (liftA _ (pt (.var (.s .z)) (numT 7)))
      ((liftA (thr 𝔸) (isNum (.var .z) 7)).star (Ref.obsA (thr 𝔸) _ ⊤ ∅))
      (liftA_mono (pt_entails_ptAny _ _))
      (by
        rw [read_postAt_num, liftA_star, pt_wk_num, obsA_wk, star_assoc]
        exact star_left_comm _ _ _)
      (by rw [free_preAt]))
  -- the exit
  refine CDerOnRev.conseq ok .part
    (P := (Ref.obsA (thr 𝔸) _ ⊤ ∅).star (liftA (thr 𝔸) (isNum (.var (.s .z)) 7)))
    (CDerOnRev.exit (fun _ h => h) .part (.var (.s .z)) (Fx.le_refl _) fun γ q hq => ?_)
    (entails_of_eq (by
      rw [free_postAt, liftA_emp, emp_star, wk_star, liftA_wk, isNum_wk, obsA_wk]
      exact star_comm _ _))
  obtain ⟨p₁, p₂, h₁, ⟨h2, h3, h4⟩, hj⟩ := hq
  refine ⟨p₁, p₂, h₁, ⟨?_, h3, h4⟩, hj⟩
  rw [mem_isNum] at h2 ⊢
  rw [val_var_z]
  exact h2

theorem proof_prog3'_derRev :
    CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) CRuleRev.NoDet
      (.reg .part lty7 prog3' (Ref.obsA (thr 𝔸) [] ⊤ ∅)
        (Fx.both Fx.detNb (Fx.both Fx.detNb Fx.one))) := by
  unfold prog3'
  refine CDerOnRev.conseq ok .part (CDerOnRev.op ok .part (f := SEOp.alloc) (numT 7) .unit
    (F := Ref.obsA (thr 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eq (by rw [alloc_preAt, liftA_emp, emp_star]))
  rw [alloc_postAt_num, obsA_wk]
  exact proof_freeExit_derRev

theorem proof_exit7_derRev :
    CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) CRuleRev.NoDet
      (.reg .part lty7 exit7 (Ref.obsA (thr 𝔸) [] ⊤ ∅) Fx.one) := by
  unfold exit7 lty7 post7
  refine CDerOnRev.exit (fun _ h => h) .part (numT 7) (Fx.le_refl _) fun γ q hq => ?_
  refine ⟨q, emp, hq, ⟨?_, rfl, rfl⟩, join_emp q⟩
  rw [mem_isNum, val_var_z, val_numT]
  exact ⟨rfl, rfl⟩

theorem proof_prog3_eqRev (b : Bool) :
    CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) CRuleRev.NoDet
      (.eqReg b lty7 prog3 exit7 (Ref.obsA (thr 𝔸) [] ⊤ ∅)) := by
  -- `alloc-free`
  refine CDerOnRev.transReg ok (r' := prog3') ?_
    (CDerOnRev.law ok (Ty := fun _ => False) (.ax (ax.allocFree (numT 7) exit7)) (fun _ h => h.elim)
      proof_prog3'_derRev proof_exit7_derRev)
  -- under the `alloc`
  unfold prog3 prog3'
  refine CDerOnRev.eqConseq ok (CDerOnRev.congOp ok (f := SEOp.alloc) (numT 7) .unit
    (F := Ref.obsA (thr 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eq (by rw [alloc_preAt, liftA_emp, emp_star]))
  rw [alloc_postAt_num, obsA_wk]
  -- `read`: the precondition has `x ↦ 7`
  have hl : ax 𝔸 (lty7 (𝔸 := 𝔸)).wk readFree (freeExitV.subst₁ (numT 7)) mid7 :=
    ax.read (.var .z) (numT 7) freeExitV (star_mono (entails_refl _) fun _ _ _ => trivial)
  rw [freeExitV_subst] at hl
  exact CDerOnRev.law ok (Ty := fun _ => False) (.ax hl) (fun _ h => h.elim) proof_readFree_derRev
    proof_freeExit_derRev

end

end Std

end SSA
