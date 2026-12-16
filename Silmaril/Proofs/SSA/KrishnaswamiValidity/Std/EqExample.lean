module

public import Silmaril.SSA.Krishnaswami9BA.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.Eff.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqExample.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Each rule that is used is a rule that is not `eq-effect`, `det` or `fix-unif`. -/
local macro "ok" : term => `(by decide)

theorem Graded.proof_freeExit_der :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part (lty7D16 (𝔸 := 𝔸)).wk freeExit9BA mid7D16 (Fx.both Fx.detNb Fx.one)) := by
  unfold freeExit9BA mid7D16 lty7D16 post7D16
  refine Graded.CDerOn.conseq ok .part (Graded.CDerOn.op ok .part (f := SEOpD16.free) _ .unit
    (F := Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅) ?_)
    (star_monoD16 (liftA_monoD16 (pt_entails_ptAnyD16 _ _)) (entails_reflD16 _))
  refine Graded.CDerOn.exit (fun _ h => h) .part _ (Fx.le_refl _) fun γ q hq => ?_
  obtain ⟨p₁, p₂, h₁, h₂, hj⟩ := hq
  refine ⟨p₂, p₁, h₂, ⟨?_, h₁.2.1, h₁.2.2⟩, join_comm hj⟩
  lg_simp; rw [mem_isNumD16, val_var_zD16, val_numTD16]
  exact ⟨rfl, h₁.1⟩

theorem Graded.proof_readFree_der :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part (lty7D16 (𝔸 := 𝔸)).wk readFree9BA mid7D16
        (Fx.both Fx.one (Fx.both Fx.detNb Fx.one))) := by
  unfold readFree9BA freeExitV9BA mid7D16 lty7D16 post7D16
  -- read, at the value `7`
  refine Graded.CDerOn.conseq ok .part (Graded.CDerOn.op ok .part (f := SEOpD16.read) _ (numTD16 7)
    (F := Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅) ?_) (entails_of_eqD16 (by rfl))
  -- free: `x ↦ 7` entails `x ↦ −`
  refine Graded.CDerOn.conseq ok .part (Graded.CDerOn.op ok .part (f := SEOpD16.free) _ .unit
    (F := (liftAD16 (thrD16 𝔸) (isNumD16 (.var .z) 7)).star (Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅)) ?_)
    (entails_frameD16 (liftAD16 _ (ptD16 (.var (.s .z)) (numTD16 7)))
      ((liftAD16 (thrD16 𝔸) (isNumD16 (.var .z) 7)).star (Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅))
      (liftA_monoD16 (pt_entails_ptAnyD16 _ _))
      (by
        lg_simp; rw [read_postAt_numD16, liftA_starD16, pt_wk_numD16, obsA_wkD16, star_assocD16]
        exact star_left_commD16 _ _ _)
      (by lg_simp; rw [free_preAtD16]))
  -- the exit
  refine Graded.CDerOn.conseq ok .part
    (P := (Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅).star (liftAD16 (thrD16 𝔸) (isNumD16 (.var (.s .z)) 7)))
    (Graded.CDerOn.exit (fun _ h => h) .part _ (Fx.le_refl _) fun γ q hq => ?_)
    (entails_of_eqD16 (by
      rw [free_postAtD16, liftA_empD16, emp_starD16, wk_starD16, liftA_wkD16, isNum_wkD16, obsA_wkD16]
      exact star_commD16 _ _))
  obtain ⟨p₁, p₂, h₁, ⟨h2, h3, h4⟩, hj⟩ := hq
  refine ⟨p₁, p₂, h₁, ⟨?_, h3, h4⟩, hj⟩
  rw [mem_isNumD16] at h2 ⊢
  rw [val_var_zD16]
  exact h2

theorem Graded.proof_prog3'_der :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part lty7D16 prog3'9BA (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅)
        (Fx.both Fx.detNb (Fx.both Fx.detNb Fx.one))) := by
  unfold prog3'9BA
  refine Graded.CDerOn.conseq ok .part (Graded.CDerOn.op ok .part (f := SEOpD16.alloc) _ .unit
    (F := Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eqD16 (by rw [alloc_preAtD16, liftA_empD16, emp_starD16]))
  lg_simp; rw [alloc_postAt_numD16, obsA_wkD16]
  exact Graded.proof_freeExit_der

theorem Graded.proof_exit7_der :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part lty7D16 exit79BA (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) Fx.one) := by
  unfold exit79BA lty7D16 post7D16
  refine Graded.CDerOn.exit (fun _ h => h) .part _ (Fx.le_refl _) fun γ q hq => ?_
  refine ⟨q, emp, hq, ⟨?_, rfl, rfl⟩, join_emp q⟩
  lg_simp; rw [mem_isNumD16, val_var_zD16, val_numTD16]
  exact ⟨rfl, rfl⟩

theorem Graded.proof_prog3_eq (b : Bool) :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.eqReg b lty7D16 prog39BA exit79BA (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅)) := by
  -- `alloc-free`
  refine Graded.CDerOn.transReg ok (r' := prog3'9BA) ?_
    (Graded.CDerOn.law ok (Ty := fun _ => False) (.ax (ax9BA.allocFree (numTD16 7) exit79BA)) (fun _ h => h.elim)
      Graded.proof_prog3'_der Graded.proof_exit7_der)
  -- under the `alloc`
  unfold prog39BA prog3'9BA
  refine Graded.CDerOn.eqConseq ok (Graded.CDerOn.congOp ok (f := SEOpD16.alloc) _ .unit
    (F := Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eqD16 (by rw [alloc_preAtD16, liftA_empD16, emp_starD16]))
  lg_simp; rw [alloc_postAt_numD16, obsA_wkD16]
  -- `read`: the precondition has `x ↦ 7`
  have hl : ax9BA 𝔸 (lty7D16 (𝔸 := 𝔸)).wk readFree9BA (freeExitV9BA.subst₁ (numTD16 7)) mid7D16 :=
    ax9BA.read (.var .z) (numTD16 7) freeExitV9BA (star_monoD16 (entails_reflD16 _) fun _ _ _ => trivial)
  rw [freeExitV_subst9BA] at hl
  exact Graded.CDerOn.law ok (Ty := fun _ => False) (.ax hl) (fun _ h => h.elim) Graded.proof_readFree_der
    Graded.proof_freeExit_der

end

end Std

end SSA
