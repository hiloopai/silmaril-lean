module

import Silmaril.SSA.KrishnaswamiTotalMode.RA.Thms
import Silmaril.SSA.NativeRATotal.Thms
import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqExample.Thms

/-!
# From Decision 76 to closed, non-atomic RA schedules

Independent Silmaril client of [Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)'s
standard soundness and allocation equation. The native transfer is a separate
[Silmaril theorem](../../../docs/ssa/ssa-v2/comparisons/native-ra-total.md).
-/

namespace SSA.RATotalModeClient

open Designated Designated.Ref Designated.SC Designated.SC.Std
open Nom SepAlg
open scoped ProdAlg

noncomputable section

private abbrev history (A : Type) [DecidableEq A] [Infinite A] :
    RAV.Over (model A).Mt (RAV.Mem A) := RAV.overT A

/-- Total soundness and native adequacy have different hypotheses. Supply a closed
entry and get the full observation back before applying the latter. -/
theorem closedNative {A : Type} [DecidableEq A] [Infinite A]
    {rules : Bool → SSA.Ref.CRuleD16 → Prop}
    (uniform : ∀ b, rules b .fixUnif → (poolEqRuns A).Unif)
    {Y : SSA.Std.sigD16.Ty} {P : CAssn (thr A) []} {Q : CAssn (thr A) [Y]} {φ : Fx}
    {r : CTm (thr A) [] .nil (.arr Y) .reg} {ε : (TotalMode.SC.Std.eff A).E []}
    (typed : TotalMode.Ref.CDerOn (specs A).lift (TotalMode.SC.Std.eff A) (ax A) rules
      (.reg .tot (.arr Y ((Designated.Ref.obsA (thr A) [Y] ⊤ ∅).star Q) φ) r P ε))
    {pre : Set (Heap A)}
    (entry : ∀ w ∈ pre, (((w, emp), Obs.obs ⊤ ∅) : LPart A (Heap A) (thr A).Fml) ∈ P.sat .unit) :
    RAV.RPoolTripleTotalV (history A).MR (St.init (r.den .unit).forget) ((history A).upPre pre)
      (RAV.plusR ((history A).upQ (fun _ => exitPostT Q) ∅)) :=
  NativeRATotal.closed_cl (history A) not_blocked (TotalMode.RAV.sound_ra_std uniform typed).1 entry

private abbrev rules (_ : Bool) (c : SSA.Ref.CRuleD16) := c ≠ .fixUnif
private theorem uniform (b : Bool) : rules b .fixUnif → (poolEqRuns ℕ).Unif :=
  fun h => absurd rfl h

private abbrev entry := Designated.Ref.obsA (thr ℕ) [] ⊤ ∅
private abbrev Der := TotalMode.Ref.CDerOn (specs ℕ).lift (TotalMode.SC.Std.eff ℕ) (ax ℕ) rules
local instance : SepAlg (LPart ℕ (Heap ℕ) (thr ℕ).Fml) := NomSepAlg.toSepAlg ℕ

private theorem seven : Der (.reg .tot lty7 exit7 entry Fx.one) := by
  unfold exit7 lty7 post7
  refine Va743ddf4.Ref.CDerOn.exit (fun _ h => h.1.2.2) .tot _ (Fx.le_refl _) fun γ p hp => ?_
  refine ⟨p, emp, hp, ⟨?_, rfl, rfl⟩, join_emp p⟩
  lg_simp
  rw [mem_isNum, Designated.SC.Std.val_var_z, val_numT]
  exact ⟨rfl, rfl⟩

/-- The original headline and its level spelling still give the same typed conclusion. -/
theorem levelSeven : (raTot (history ℕ) (thr ℕ)).ValidReg lty7 exit7 entry :=
  (TotalMode.RAV.sound_ra_std_lvl uniform seven).1

/-- Interpret the allocate/read/free equation at either flag. The pool equality
transports hereditary validity at the precise post for 7. -/
theorem allocation (b : Bool) :
    (TotalMode.Ref.raTotCl (history ℕ) (thr ℕ)).ValidReg lty7 prog3 entry := by
  have eqn : Der (.eqReg b lty7 prog3 exit7 entry) :=
    (Va743ddf4.SC.Std.prog3_eq b).mono fun _ _ h => h.2.2
  have valid := (TotalMode.RAV.sound_ra_std uniform seven).1
  apply (TotalMode.Ref.raTotCl_validReg_sc (history ℕ)).2
  exact SSA.SC.CEqRegRuns.totCl SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    (TotalMode.RAV.sound_ra_std uniform eqn) ((TotalMode.Ref.raTotCl_validReg_sc (history ℕ)).1 valid)

/-- Every admitted framed RA start satisfies the native total triple. -/
theorem allocationNative (b : Bool) :
    RAV.RPoolTripleTotalV (history ℕ).MR (St.init ((prog3 (𝔸 := ℕ)).den .unit).forget)
      ((history ℕ).upPre {emp}) (RAV.plusR ((history ℕ).upQ (fun _ => exitPostT post7) ∅)) := by
  apply NativeRATotal.closed_cl (history ℕ) not_blocked (allocation b)
  rintro _ rfl
  exact ⟨rfl, rfl⟩

/-- The canonical lift admits the empty SC heap. An RA schedule actually returns. -/
theorem allocationReturns (b : Bool) :
    ∃ B x V m, RAV.RPoolExitsV (history ℕ).MR
      (St.init ((prog3 (𝔸 := ℕ)).den .unit).forget, RAV.Views.init ((history ℕ).vlift emp))
      ((history ℕ).lift emp) B x V m :=
  NativeRATotal.exists_exit (history ℕ) (allocationNative b)
    ⟨(history ℕ).erase_lift emp, (history ℕ).cur_lift emp⟩ (join_emp _)

end
end SSA.RATotalModeClient
