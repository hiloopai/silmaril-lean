module

import Silmaril.SSA.KrishnaswamiRoTot.RA.Thms
import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqExample.Thms

/-!
Independent client of [Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)'s
[total read-only rule and RA end theorems](../../../docs/ssa/ssa-v2/krishnaswami-ro-tot-ra.md).
-/

namespace SSA.RoTotRAClient

open Designated Designated.Ref Designated.SC Designated.SC.Std
open V029ee33c.Ref (CRule CDerOn)
open Vff77e904.SC.Std (eff)
open Nom SepAlg
open scoped ProdAlg

noncomputable section

local instance : SepAlg (LPart ℕ (Heap ℕ) (thr ℕ).Fml) := NomSepAlg.toSepAlg ℕ

private abbrev rules (_ : Bool) (c : CRule) := c ≠ .fixUnif
private abbrev Der := CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ) rules
private abbrev entry := Designated.Ref.obsA (thr ℕ) [] ⊤ ∅
private abbrev bare : LTyR (thr ℕ).parts [] (.arr (.base SSA.Std.SBase.val)) :=
  LTyR.arr (I := (thr ℕ).parts) (Ty.base SSA.Std.SBase.val) post7 Fx.one

private theorem seven : Der (.reg .tot bare exit7 .emp Fx.one) := by
  unfold exit7 bare post7
  refine CDerOn.exit (fun _ h => h.1.2.2) .tot _ (Fx.le_refl _) fun γ p hp => ?_
  obtain rfl := hp
  refine ⟨?_, rfl, rfl⟩
  lg_simp
  rw [mem_isNum, Designated.SC.Std.val_var_z, val_numT]
  exact ⟨rfl, rfl⟩

private theorem free : V029ee33c.Ref.LTyR.LocksetFree bare :=
  fun γ e => Designated.Ref.CAssn.LocksetFree.liftA (T := thr ℕ) (Γ := [.base SSA.Std.SBase.val]) _ (γ, e)

/-- Use a lockset-free stoup first. Carry the full observation as the frame of
the total rule, then reorder the exit assertion. -/
theorem framed : Der (.reg .tot lty7 exit7 entry (Fx.both Fx.one Fx.one)) := by
  have h := CDerOn.roInvTot (show rules false .roInvTot by decide) seven (Fx.has_one .ro)
    free (.emp : CAssn (thr ℕ) []) entry Fx.one
  refine CDerOn.narrowReg (by decide) .tot (CDerOn.conseq (by decide) .tot h ?_) ?_
  · intro γ p hp
    exact ⟨emp, p, ⟨rfl, rfl⟩, hp, join_comm (join_emp p)⟩
  · refine .arr ?_ (Fx.one_le _)
    rintro γ p ⟨a, b, ⟨ha, _⟩, hb, hj⟩
    exact ⟨b, a, hb, ha, join_comm hj⟩

private abbrev history : RAV.Over (model ℕ).Mt (RAV.Mem ℕ) := RAV.overT ℕ

local instance : SepAlg (Tok ℕ (thr ℕ).Fml) := NomSepAlg.toSepAlg ℕ

private theorem admitted : ∀ w ∈ ({emp} : Set (Heap ℕ)),
    (((w, emp), Obs.obs ⊤ ∅) : LPart ℕ (Heap ℕ) (thr ℕ).Fml) ∈ entry.sat .unit := by
  rintro _ rfl
  exact ⟨rfl, rfl⟩

/-- This set enables the new typing rule, so the level theorem cannot be
applied directly to it. The canonical lift of the empty heap is an admitted start. -/
theorem enabled : rules false .roInvTot ∧
    (history.vlift emp, history.lift emp) ∈ history.upPre {emp} :=
  ⟨by decide, history.erase_lift emp, history.cur_lift emp⟩

/-- The guarded soundness theorem gives a native total triple at the return post for 7. -/
theorem nativeSeven :
    history.PoolTripleTotalV (St.init ((exit7 (𝔸 := ℕ) (Γ := [])).den .unit).forget)
      (history.upPre {emp}) (RAV.plusR (history.upQ (fun _ => exitPostT post7) ∅)) :=
  V029ee33c.RAV.run_tripleTotal_std (fun _ h => absurd rfl h) framed admitted

/-- Forget just the typing mode and obtain the partial conclusion at the same rule set. -/
theorem partialSeven :
    history.PoolTripleV (St.init ((exit7 (𝔸 := ℕ) (Γ := [])).den .unit).forget)
      (history.upPre {emp}) (RAV.plusR (history.upQ (fun _ =>
        exitPost ((Designated.Ref.obsA (thr ℕ) [_] ⊤ ∅).star post7) (Obs.obs ⊤ ∅)) ∅)) :=
  V029ee33c.RAV.run_triple_std_noUnif (fun _ h => h rfl)
    (CDerOn.forgetReg (by decide) framed) admitted

/-- Disabling the new typing rule suffices for the level theorem. No condition
at the other flag is required for this rule. -/
theorem readLevel {Rl : Bool → CRule → Prop}
    (hU : ∀ b, Rl b .fixUnif → (poolEqRuns ℕ).Unif)
    (hT : ¬ Rl false .roInvTot) {j : Vff77e904.Ref.CJudg (thr ℕ) (eff ℕ)}
    (h : CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ) Rl j) :
    j.SemIn (V63e9a0d7.Ref.raRunsSafety history specs_valid) fun _ => poolEqRuns ℕ :=
  V029ee33c.RAV.sound_ra_std_lvl hU hT h

/-- The erased CAS example has a partial triple on stage actions alone. -/
theorem atomicCAS :
    RAV.RPoolTripleV (RAV.Atomic.mach ℕ)
      (St.init ((Designated.RAV.Atomic.casOnce (𝔸 := ℕ)).erased.den₀ (Designated.RAV.Atomic.iThr ℕ)
        ((Designated.RAV.Atomic.interp ℕ (RAV.Atomic.Counting.IFam ℕ)).cenv .nil .unit)))
      ((RAV.over ℕ).upPre {emp}) (Designated.RAV.Atomic.plusW (Designated.Ref.exitQ Designated.RAV.Atomic.postC
        (Obs.obs ⊤ ∅))) :=
  V029ee33c.RAV.Atomic.casOnce_er_run

end
end SSA.RoTotRAClient
