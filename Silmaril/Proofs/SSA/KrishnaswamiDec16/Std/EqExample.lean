module

public import Silmaril.SSA.KrishnaswamiDec16.Std.EqExample.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqExample.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Each rule that is used is a rule that is not `eq-effect`, `det` or `fix-unif`. -/
local macro "ok" : term => `(by decide)

theorem proof_freeExit_derD16 :
    CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part (lty7D16 (𝔸 := 𝔸)).wk freeExitD16 mid7D16 (SFx.both SFx.detNb SFx.one)) := by
  unfold freeExitD16 mid7D16 lty7D16 post7D16
  refine CDerOnD16.conseq ok .part (CDerOnD16.op ok .part (f := SEOpD16.free) (.var .z) .unit
    (F := Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅) ?_)
    (star_monoD16 (liftA_monoD16 (pt_entails_ptAnyD16 _ _)) (entails_reflD16 _))
  refine CDerOnD16.exit (fun _ h => h) .part (numTD16 7) (Fx.le_refl _) fun γ q hq => ?_
  obtain ⟨p₁, p₂, h₁, h₂, hj⟩ := hq
  refine ⟨p₂, p₁, h₂, ⟨?_, h₁.2.1, h₁.2.2⟩, join_comm hj⟩
  rw [mem_isNumD16, val_var_zD16, val_numTD16]
  exact ⟨rfl, h₁.1⟩

theorem proof_readFree_derD16 :
    CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part (lty7D16 (𝔸 := 𝔸)).wk readFreeD16 mid7D16
        (SFx.both SFx.one (SFx.both SFx.detNb SFx.one))) := by
  unfold readFreeD16 freeExitVD16 mid7D16 lty7D16 post7D16
  -- read, at the value `7`
  refine CDerOnD16.conseq ok .part (CDerOnD16.op ok .part (f := SEOpD16.read) (.var .z) (numTD16 7)
    (F := Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅) ?_) (entails_of_eqD16 (by rfl))
  -- free: `x ↦ 7` entails `x ↦ −`
  refine CDerOnD16.conseq ok .part (CDerOnD16.op ok .part (f := SEOpD16.free) (.var (.s .z)) .unit
    (F := (liftAD16 (thrD16 𝔸) (isNumD16 (.var .z) 7)).star (Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅)) ?_)
    (entails_frameD16 (liftAD16 _ (ptD16 (.var (.s .z)) (numTD16 7)))
      ((liftAD16 (thrD16 𝔸) (isNumD16 (.var .z) 7)).star (Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅))
      (liftA_monoD16 (pt_entails_ptAnyD16 _ _))
      (by
        rw [read_postAt_numD16, liftA_starD16, pt_wk_numD16, obsA_wkD16, star_assocD16]
        exact star_left_commD16 _ _ _)
      (by rw [free_preAtD16]))
  -- the exit
  refine CDerOnD16.conseq ok .part
    (P := (Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅).star (liftAD16 (thrD16 𝔸) (isNumD16 (.var (.s .z)) 7)))
    (CDerOnD16.exit (fun _ h => h) .part (.var (.s .z)) (Fx.le_refl _) fun γ q hq => ?_)
    (entails_of_eqD16 (by
      rw [free_postAtD16, liftA_empD16, emp_starD16, wk_starD16, liftA_wkD16, isNum_wkD16, obsA_wkD16]
      exact star_commD16 _ _))
  obtain ⟨p₁, p₂, h₁, ⟨h2, h3, h4⟩, hj⟩ := hq
  refine ⟨p₁, p₂, h₁, ⟨?_, h3, h4⟩, hj⟩
  rw [mem_isNumD16] at h2 ⊢
  rw [val_var_zD16]
  exact h2

theorem proof_prog3'_derD16 :
    CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part lty7D16 prog3'D16 (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅)
        (SFx.both SFx.detNb (SFx.both SFx.detNb SFx.one))) := by
  unfold prog3'D16
  refine CDerOnD16.conseq ok .part (CDerOnD16.op ok .part (f := SEOpD16.alloc) (numTD16 7) .unit
    (F := Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eqD16 (by rw [alloc_preAtD16, liftA_empD16, emp_starD16]))
  rw [alloc_postAt_numD16, obsA_wkD16]
  exact proof_freeExit_derD16

theorem proof_exit7_derD16 :
    CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part lty7D16 exit7D16 (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) SFx.one) := by
  unfold exit7D16 lty7D16 post7D16
  refine CDerOnD16.exit (fun _ h => h) .part (numTD16 7) (Fx.le_refl _) fun γ q hq => ?_
  refine ⟨q, emp, hq, ⟨?_, rfl, rfl⟩, join_emp q⟩
  rw [mem_isNumD16, val_var_zD16, val_numTD16]
  exact ⟨rfl, rfl⟩

theorem proof_prog3_eqD16 (b : Bool) :
    CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) (fun _ => CRuleD16.NoDet)
      (.eqReg b lty7D16 prog3D16 exit7D16 (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅)) := by
  -- `alloc-free`
  refine CDerOnD16.transReg ok (r' := prog3'D16) ?_
    (CDerOnD16.law ok (Ty := fun _ => False) (.ax (axD16.allocFree (numTD16 7) exit7D16)) (fun _ h => h.elim)
      proof_prog3'_derD16 proof_exit7_derD16)
  -- under the `alloc`
  unfold prog3D16 prog3'D16
  refine CDerOnD16.eqConseq ok (CDerOnD16.congOp ok (f := SEOpD16.alloc) (numTD16 7) .unit
    (F := Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eqD16 (by rw [alloc_preAtD16, liftA_empD16, emp_starD16]))
  rw [alloc_postAt_numD16, obsA_wkD16]
  -- `read`: the precondition has `x ↦ 7`
  have hl : axD16 𝔸 (lty7D16 (𝔸 := 𝔸)).wk readFreeD16 (freeExitVD16.subst₁ (numTD16 7)) mid7D16 :=
    axD16.read (.var .z) (numTD16 7) freeExitVD16 (star_monoD16 (entails_reflD16 _) fun _ _ _ => trivial)
  rw [freeExitV_substD16] at hl
  exact CDerOnD16.law ok (Ty := fun _ => False) (.ax hl) (fun _ h => h.elim) proof_readFree_derD16
    proof_freeExit_derD16

end

end Std

end SSA
