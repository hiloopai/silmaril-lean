module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.UnitDeadlock.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/UnitDeadlock.lean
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

variable {Ax : Designated.Ref.CAx (thr 𝔸)}

local macro "ok" : term => `(by decide)

theorem proof_dlChild_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Ref.CRule.NoEqEffectA1) (.reg μ
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit, Ty.base SSA.Std.SBase.lck]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfE.wk.assn) Fx.one)
      dlChild ((Designated.Ref.obsA (thr 𝔸) [Ty.base SSA.Std.SBase.lck] ((1 : ℕ) : WithTop ℕ) ∅).star halfE.assn)
      SSA.Std.dlEffC) := by
  unfold dlChild SSA.Std.dlEffC
  lg_simp
  refine CDerOn.conseq ok μ (CDerOn.acquire ok μ (R := empR.wk) (F := Assn.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := ∅) (x := 1 / 2) (hx := SSA.Std.half_pos') (hx' := SSA.Std.half_le_one)
    (fun _ => ⟨WithTop.coe_lt_coe.2 Nat.zero_lt_one,
      fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eq (by lg_simp; rw [halfE_assn, star_emp]))
  refine CDerOn.conseq ok μ (CDerOn.release ok μ (R := empR.wk) (F := Assn.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := insert 0 ∅) (x := 1 / 2) (hx := SSA.Std.half_pos')
    (hx' := SSA.Std.half_le_one) (fun _ _ => thr_noHeld _) ?_)
    (entails_of_eq rfl)
  refine CDerOn.conseq ok μ
    (P := (Designated.Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ∅).star halfE.assn)
    (CDerOn.exit (fun _ h => h.1.1) μ _ (Fx.le_refl _) fun _ _ hq => hq)
    (entails_of_eq ?_)
  show ((Designated.Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ((insert 0 (∅ : Finset ℕ)).erase 0)).star
    _).star _ = _
  rw [obsA_erase_insert, star_emp, halfE_assn]
  lg_simp

theorem proof_dlProg_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Ref.CRule.NoEqEffectA1) (.reg .part
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit] ⊤ ∅).star Assn.emp) Fx.one)
      dlProg (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) SSA.Std.dlEff) := by
  unfold dlProg SSA.Std.dlEff
  -- newlock
  refine CDerOn.conseq ok .part (CDerOn.newlock ok .part (R := empR)
    (F := Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅) (fun _ _ => thr_precise _) (fun _ _ _ => thr_noHeld _) ?_)
    (entails_of_eq (by rw [empR_assn, emp_star]))
  -- acquire, of the whole lock
  refine CDerOn.conseq ok .part (CDerOn.acquire ok .part (R := empR.wk) (F := Assn.emp)
    (m := ⊤) (O := ∅) (x := 1) (hx := one_pos) (hx' := le_refl 1)
    (fun _ => ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eq (by
      rw [obsA_wk, star_emp]
      exact star_comm _ _))
  -- fork: `held_1` is `held_½ ∗ lock_½`, and the child takes `lock_½`
  refine CDerOn.conseq ok .part (CDerOn.forkObs (fun _ h => h.1.1) .part (P := halfE) (Q := halfE)
    (F := (heldA (1 / 2) SSA.Std.half_pos' SSA.Std.half_le_one (.var .z) empR.wk).star
      (Designated.Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)))
    (Φ := Assn.top) Assn.isPure_top (fun _ _ _ => trivial)
    (fun _ _ => thr_precise _) (fun _ _ => thr_noHeld _)
    (CDerOn.conseq ok .part (proof_dlChild_der .part) fun _ _ hw => hw.1) ?_)
    (entails_of_eq (by
      lg_simp
      rw [empR_assn₁, star_emp, star_emp, heldA_half, halfE_assn]
      ac_rfl))
  -- join: the parent holds the lock, and gets the half of the child
  refine CDerOn.conseq ok .part (CDerOn.join ok (Q := halfE.wk)
    (F := (heldA (1 / 2) SSA.Std.half_pos' SSA.Std.half_le_one (.var (.s .z)) empR.wk.wk).star
      (Designated.Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅))) ?_)
    (entails_of_eq (by rw [wk_star, cellA_wk, obsA_wk]; rfl))
  -- release, of the half that is held
  refine CDerOn.conseq ok .part (CDerOn.release ok .part (R := empR.wk.wk)
    (F := lockA (1 / 2) SSA.Std.half_pos' SSA.Std.half_le_one (.var (.s .z)) empR.wk.wk)
    (m := ⊤) (O := insert 0 ∅) (x := 1 / 2) (hx := SSA.Std.half_pos') (hx' := SSA.Std.half_le_one)
    (fun _ _ => thr_noHeld _) ?_)
    (entails_of_eq (by
      lg_simp
      rw [assn_wk, halfE_assn, cellA_wk, empR_assn₂, star_emp]
      ac_rfl))
  -- destroy: the two halves of the lock
  refine CDerOn.conseq ok .part (CDerOn.destroy ok .part (R := empR.wk.wk)
    (F := Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅) ?_)
    (entails_of_eq (by
      show ((Designated.Ref.obsA (thr 𝔸) _ ⊤ ((insert 0 (∅ : Finset ℕ)).erase 0)).star _).star _ = _
      rw [obsA_erase_insert, lockA_half]
      ac_rfl))
  -- the exit
  refine CDerOn.conseq ok .part (P := (Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅).star Assn.emp)
    (CDerOn.exit (fun _ h => h.1.1) .part _ (Fx.le_refl _) fun γ q hq => hq)
    (entails_of_eq (by
      rw [empR_assn₂]
      exact star_comm _ _))

end

end SC.Std

end SSA.Vff77e904
