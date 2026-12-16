module

public import Silmaril.SSA.Krishnaswami9BA.Std.UnitDeadlock.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.UnitPred.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/UnitDeadlock.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx9BA (thrD16 𝔸)}

/-- The rule is not `eq-effect`. -/
local macro "ok" : term => `(by decide)

theorem Graded.proof_dlChild_der (μ : Mode) :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit, Ty.base SBase.lck]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfE.wk.assn) Fx.one)
      dlChild ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.lck] ((1 : ℕ) : WithTop ℕ) ∅).star halfE.assn)
      dlEffC) := by
  unfold dlChild dlEffC
  lg_simp
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.acquire ok μ (R := empR.wk) (F := AssnD16.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := ∅) (x := 1 / 2) (hx := half_pos') (hx' := half_le_one)
    (fun _ => ⟨WithTop.coe_lt_coe.2 Nat.zero_lt_one,
      fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eqD16 (by lg_simp; rw [halfE_assn, star_empD16]))
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.release ok μ (R := empR.wk) (F := AssnD16.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := insert 0 ∅) (x := 1 / 2) (hx := half_pos')
    (hx' := half_le_one) (fun _ _ => thr_noHeldD16 _) ?_)
    (entails_of_eqD16 rfl)
  refine Graded.CDerOn.conseq ok μ
    (P := (Ref.obsAD16 (thrD16 𝔸) _ ((1 : ℕ) : WithTop ℕ) ∅).star halfE.assn)
    (Graded.CDerOn.exit (fun _ h => h.1) μ _ (Fx.le_refl _) fun _ _ hq => hq)
    (entails_of_eqD16 ?_)
  show ((Ref.obsAD16 (thrD16 𝔸) _ ((1 : ℕ) : WithTop ℕ) ((insert 0 (∅ : Finset ℕ)).erase 0)).star
    _).star _ = _
  rw [obsA_erase_insertD16, star_empD16, halfE_assn]
  lg_simp

theorem Graded.proof_dlProg_der :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg .part
      (.arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit] ⊤ ∅).star AssnD16.emp) Fx.one)
      dlProg (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) dlEff) := by
  unfold dlProg dlEff
  -- newlock
  refine Graded.CDerOn.conseq ok .part (Graded.CDerOn.newlock ok .part (R := empR)
    (F := Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅) (fun _ _ => thr_preciseD16 _) (fun _ _ _ => thr_noHeldD16 _) ?_)
    (entails_of_eqD16 (by rw [empR_assn, emp_starD16]))
  -- acquire, of the whole lock
  refine Graded.CDerOn.conseq ok .part (Graded.CDerOn.acquire ok .part (R := empR.wk) (F := AssnD16.emp)
    (m := ⊤) (O := ∅) (x := 1) (hx := one_pos) (hx' := le_refl 1)
    (fun _ => ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eqD16 (by
      rw [obsA_wkD16, star_empD16]
      exact star_commD16 _ _))
  -- fork: `held_1` is `held_½ ∗ lock_½`, and the child takes `lock_½`
  refine Graded.CDerOn.conseq ok .part (Graded.CDerOn.forkObs (fun _ h => h.1) .part (P := halfE) (Q := halfE)
    (F := (heldAD16 (1 / 2) half_pos' half_le_one (.var .z) empR.wk).star
      (Ref.obsAD16 (thrD16 𝔸) _ ⊤ (insert 0 ∅)))
    (Φ := AssnD16.top) AssnD16.isPure_top (fun _ _ _ => trivial)
    (fun _ _ => thr_preciseD16 _) (fun _ _ => thr_noHeldD16 _)
    (Graded.CDerOn.conseq ok .part (Graded.proof_dlChild_der .part) fun _ _ hw => hw.1) ?_)
    (entails_of_eqD16 (by
      lg_simp
      rw [empR_assn₁, star_empD16, star_empD16, heldA_half, halfE_assn]
      ac_rfl))
  -- join: the parent holds the lock, and gets the half of the child
  refine Graded.CDerOn.conseq ok .part (Graded.CDerOn.join ok (Q := halfE.wk)
    (F := (heldAD16 (1 / 2) half_pos' half_le_one (.var (.s .z)) empR.wk.wk).star
      (Ref.obsAD16 (thrD16 𝔸) _ ⊤ (insert 0 ∅))) ?_)
    (entails_of_eqD16 (by rw [wk_starD16, cellA_wkD16, obsA_wkD16]; rfl))
  -- release, of the half that is held
  refine Graded.CDerOn.conseq ok .part (Graded.CDerOn.release ok .part (R := empR.wk.wk)
    (F := lockAD16 (1 / 2) half_pos' half_le_one (.var (.s .z)) empR.wk.wk)
    (m := ⊤) (O := insert 0 ∅) (x := 1 / 2) (hx := half_pos') (hx' := half_le_one)
    (fun _ _ => thr_noHeldD16 _) ?_)
    (entails_of_eqD16 (by
      lg_simp
      rw [assn_wkD16, halfE_assn, cellA_wkD16, empR_assn₂, star_empD16]
      ac_rfl))
  -- destroy: the two halves of the lock
  refine Graded.CDerOn.conseq ok .part (Graded.CDerOn.destroy ok .part (R := empR.wk.wk)
    (F := Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅) ?_)
    (entails_of_eqD16 (by
      show ((Ref.obsAD16 (thrD16 𝔸) _ ⊤ ((insert 0 (∅ : Finset ℕ)).erase 0)).star _).star _ = _
      rw [obsA_erase_insertD16, lockA_halfD16]
      ac_rfl))
  -- the exit
  refine Graded.CDerOn.conseq ok .part (P := (Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅).star AssnD16.emp)
    (Graded.CDerOn.exit (fun _ h => h.1) .part _ (Fx.le_refl _) fun γ q hq => hq)
    (entails_of_eqD16 (by
      rw [empR_assn₂]
      exact star_commD16 _ _))

end

end Std

end SSA
