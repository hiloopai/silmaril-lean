module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.UnitDeadlock.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EffStd.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/UnitDeadlock.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (SBase)
open Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Designated.Ref.CAx (thr 𝔸)}

theorem proof_dlChild_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => CRule.NoEqEffectA1) (.reg μ
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit, Ty.base SBase.lck]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfE.wk.assn) Fx.one)
      dlChild ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.lck] ((1 : ℕ) : WithTop ℕ) ∅).star halfE.assn)
      SSA.Std.dlEffC) := by
  unfold dlChild SSA.Std.dlEffC
  dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]
  refine CDerOn.conseq (by decide) μ (CDerOn.acquire (by decide) μ (R := empR.wk) (F := Assn.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := ∅) (x := 1 / 2) (hx := SSA.Std.half_pos') (hx' := SSA.Std.half_le_one)
    (fun _ => ⟨WithTop.coe_lt_coe.2 Nat.zero_lt_one,
      fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eq (by dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]; rw [halfE_assn, star_emp]; rfl))
  refine CDerOn.conseq (by decide) μ (CDerOn.release (by decide) μ (R := empR.wk) (F := Assn.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := insert 0 ∅) (x := 1 / 2) (hx := SSA.Std.half_pos')
    (hx' := SSA.Std.half_le_one) (fun _ _ => thr_noHeld _) ?_)
    (entails_of_eq rfl)
  refine CDerOn.conseq (by decide) μ
    (P := (Designated.Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ∅).star halfE.assn)
    (CDerOn.exit (fun _ h => h.1.1) μ _ (Fx.le_refl _) fun _ _ hq => hq)
    (entails_of_eq ?_)
  show ((Designated.Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ((insert 0 (∅ : Finset ℕ)).erase 0)).star
    _).star _ = _
  rw [obsA_erase_insert, star_emp, halfE_assn]
  dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]
  rfl

theorem proof_dlProg_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => CRule.NoEqEffectA1) (.reg .part
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit] ⊤ ∅).star Assn.emp) Fx.one)
      dlProg (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) SSA.Std.dlEff) := by
  unfold dlProg SSA.Std.dlEff
  refine CDerOn.conseq (by decide) .part (CDerOn.newlock (by decide) .part (R := empR)
    (F := Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅) (fun _ _ => thr_precise _) (fun _ _ _ => thr_noHeld _) ?_)
    (entails_of_eq (by rw [empR_assn, emp_star]))
  refine CDerOn.conseq (by decide) .part (CDerOn.acquire (by decide) .part (R := empR.wk) (F := Assn.emp)
    (m := ⊤) (O := ∅) (x := 1) (hx := one_pos) (hx' := le_refl 1)
    (fun _ => ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eq (by
      rw [obsA_wk, star_emp]
      exact star_comm _ _))
  refine CDerOn.conseq (by decide) .part (CDerOn.forkObs (fun _ h => h.1.1) .part (P := halfE) (Q := halfE)
    (F := (heldA (1 / 2) SSA.Std.half_pos' SSA.Std.half_le_one (.var .z) empR.wk).star
      (Designated.Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)))
    (Φ := Assn.top) Assn.isPure_top (fun _ _ _ => trivial)
    (fun _ _ => thr_precise _) (fun _ _ => thr_noHeld _)
    (CDerOn.conseq (by decide) .part (proof_dlChild_der .part) fun _ _ hw => hw.1) ?_)
    (entails_of_eq (by
      dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]
      rw [empR_assn₁, star_emp, star_emp, heldA_half, halfE_assn]
      rw [star_comm, star_comm (heldA ..), star_assoc]
      rfl))
  refine CDerOn.conseq (by decide) .part (CDerOn.join (by decide) (Q := halfE.wk)
    (F := (heldA (1 / 2) SSA.Std.half_pos' SSA.Std.half_le_one (.var (.s .z)) empR.wk.wk).star
      (Designated.Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅))) ?_)
    (entails_of_eq (by rw [wk_star, cellA_wk, obsA_wk]; rfl))
  refine CDerOn.conseq (by decide) .part (CDerOn.release (by decide) .part (R := empR.wk.wk)
    (F := lockA (1 / 2) SSA.Std.half_pos' SSA.Std.half_le_one (.var (.s .z)) empR.wk.wk)
    (m := ⊤) (O := insert 0 ∅) (x := 1 / 2) (hx := SSA.Std.half_pos') (hx' := SSA.Std.half_le_one)
    (fun _ _ => thr_noHeld _) ?_)
    (entails_of_eq (by
      dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]
      rw [assn_wk, halfE_assn, cellA_wk, empR_assn₂, star_emp]
      rw [star_comm, star_comm (heldA ..)]
      rfl))
  refine CDerOn.conseq (by decide) .part (CDerOn.destroy (by decide) .part (R := empR.wk.wk)
    (F := Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅) ?_)
    (entails_of_eq (by
      show ((Designated.Ref.obsA (thr 𝔸) _ ⊤ ((insert 0 (∅ : Finset ℕ)).erase 0)).star _).star _ = _
      rw [obsA_erase_insert, lockA_half]
      rw [star_assoc, star_comm]
      rfl))
  refine CDerOn.conseq (by decide) .part (P := (Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅).star Assn.emp)
    (CDerOn.exit (fun _ h => h.1.1) .part _ (Fx.le_refl _) fun γ q hq => hq)
    (entails_of_eq (by
      rw [empR_assn₂]
      exact star_comm _ _))

end

end SSA.V029ee33c.SC.Std
