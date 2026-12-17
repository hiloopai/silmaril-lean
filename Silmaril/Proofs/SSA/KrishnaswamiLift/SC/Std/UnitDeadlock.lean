module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.UnitDeadlock.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Thms
public import Silmaril.SSA.KrishnaswamiLift.SC.Std.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/UnitDeadlock.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open _root_.SSA.Std (SBase dlEff dlEffC)
open _root_.SSA.V60339516.Ref (CDerOn)
open _root_.SSA.Std (half_pos' half_le_one)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : CAx (thr 𝔸)}

local macro "ok" : term => `(by decide)

namespace Proofs

theorem dlChild_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Vff77e904.Ref.CRule.NoEqEffectA1) (.reg μ
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit, Ty.base SBase.lck]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfE.wk.assn) Fx.one)
      dlChild ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.lck] ((1 : ℕ) : WithTop ℕ) ∅).star halfE.assn)
      dlEffC) := by
  unfold dlChild dlEffC
  lg_simp
  refine CDerOn.conseq ok μ (CDerOn.acquire ok μ (R := empR.wk) (F := Assn.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := ∅) (x := 1 / 2) (hx := half_pos') (hx' := half_le_one)
    (fun _ => ⟨WithTop.coe_lt_coe.2 Nat.zero_lt_one,
      fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eq (by lg_simp; rw [halfE_assn, star_emp]))
  refine CDerOn.conseq ok μ (CDerOn.release ok μ (R := empR.wk) (F := Assn.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := insert 0 ∅) (x := 1 / 2) (hx := half_pos')
    (hx' := half_le_one) (fun _ _ => thr_noHeld _) ?_)
    (entails_of_eq rfl)
  refine CDerOn.conseq ok μ
    (P := (Designated.Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ∅).star halfE.assn)
    (V2cf150ea.Ref.CDerOn.exit (fun _ h => h.1.1) μ _ (Fx.le_refl _) fun _ _ hq => hq)
    (entails_of_eq ?_)
  show ((Designated.Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ((insert 0 (∅ : Finset ℕ)).erase 0)).star
    _).star _ = _
  rw [obsA_erase_insert, star_emp, halfE_assn]
  lg_simp

theorem dlProg_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Vff77e904.Ref.CRule.NoEqEffectA1) (.reg .part
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit] ⊤ ∅).star Assn.emp) Fx.one)
      dlProg (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) dlEff) := by
  unfold dlProg dlEff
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
  refine CDerOn.conseq ok .part (V2cf150ea.Ref.CDerOn.forkObs (fun _ h => h.1.1) .part (P := halfE) (Q := halfE)
    (F := (heldA (1 / 2) half_pos' half_le_one (.var .z) empR.wk).star
      (Designated.Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)))
    (Φ := Assn.top) Assn.isPure_top (fun _ _ _ => trivial)
    (fun _ _ => thr_precise _) (fun _ _ => thr_noHeld _)
    (CDerOn.conseq ok .part (dlChild_der .part) fun _ _ hw => hw.1) ?_)
    (entails_of_eq (by
      lg_simp
      rw [empR_assn₁, star_emp, star_emp, heldA_half, halfE_assn]
      ac_rfl))
  -- join: the parent holds the lock, and gets the half of the child
  refine CDerOn.conseq ok .part (CDerOn.join ok (Q := halfE.wk)
    (F := (heldA (1 / 2) half_pos' half_le_one (.var (.s .z)) empR.wk.wk).star
      (Designated.Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅))) ?_)
    (entails_of_eq (by rw [wk_star, cellA_wk, obsA_wk]; rfl))
  -- release, of the half that is held
  refine CDerOn.conseq ok .part (CDerOn.release ok .part (R := empR.wk.wk)
    (F := lockA (1 / 2) half_pos' half_le_one (.var (.s .z)) empR.wk.wk)
    (m := ⊤) (O := insert 0 ∅) (x := 1 / 2) (hx := half_pos') (hx' := half_le_one)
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
    (V2cf150ea.Ref.CDerOn.exit (fun _ h => h.1.1) .part _ (Fx.le_refl _) fun γ q hq => hq)
    (entails_of_eq (by
      rw [empR_assn₂]
      exact star_comm _ _))

end Proofs

end SSA.V2cf150ea.SC.Std
