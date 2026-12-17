module

import Silmaril.SSA.KrishnaswamiStep2.Std.DetConv.Thms
import Silmaril.SSA.KrishnaswamiStep2.Conc.AssnLaws.Thms
import Silmaril.SSA.KrishnaswamiStep2.RA.Atomic.StageEff.Thms
import Silmaril.SSA.RunEffects.Heap.Thms
import Silmaril.SSA.KrishnaswamiSwitch.Thms

/-! Silmaril clients of Neel Krishnaswami's ssa-v2 at ff77e904.
Compare the two algebras on the same syntax and derive the whole-share
acquire followed by a jump to the exit. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.Vff77e904.Client

open Designated Designated.Ref Designated.SC.Std RunEffects.Example
open scoped ProdAlg
noncomputable section

variable {A : Type} [DecidableEq A] [Infinite A]

theorem algebraBoundary {Γ : Ctx SSA.Std.sigD16}
    (v : Tm SSA.Std.sigD16 .pure Γ (.base (thr A).lck)) :
    (Designated.SC.Std.eff A).acquire1 v = Fx.none ∧
    (SC.Std.eff A).acquire v = Fx.none ∧
    (SC.Std.eff A).acquire1 v = Fx.nbOnly ∧
    (SC.Std.eff A).acquire1Any (Γ := Γ) = Fx.nbOnly :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem noAcquire1_false : ¬ (SC.Std.eff A).NoAcquire1 := by
  intro h
  exact h (Γ := context) .nb (.var .z) trivial

-- This set admits acquire₁ and discharges the two remaining standard
-- soundness premises by excluding fixUnif and roInv.
abbrev rules (_ : Bool) (c : SSA.Ref.CRuleD16) : Prop := c.NoDetRo

theorem permissions (b : Bool) : rules b .acquire1 ∧ ¬ Ref.CRule.NoDetRoA1 .acquire1 := by
  change SSA.Ref.CRuleD16.NoDetRo .acquire1 ∧ _
  decide

theorem input (γ : (model A).env context) : ((before 1 one_pos (le_refl 1)).sat γ).Nonempty :=
  ⟨_, before_mem 1 one_pos (le_refl 1) γ⟩

theorem wholeTyped :
    Ref.CDerOn (specs A).lift (SC.Std.eff A) (ax A) rules
      (.reg .part (after 1 one_pos (le_refl 1)) takeLock (before 1 one_pos (le_refl 1))
        (Fx.nbOnly.both Fx.one)) := by
  have inc (c : SSA.Ref.CRuleD16) (h : Ref.CRule.NoDetRoA1 c) : rules false c :=
    ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩
  have jump : Ref.CDerOn (specs A).lift (SC.Std.eff A) (ax A) rules
      (.reg .part (after 1 one_pos (le_refl 1))
        (.app .stoup .unit : CTm (thr A) context (Comp.all _) (.arr .unit) .reg)
        (held 1 one_pos (le_refl 1)) Fx.one) :=
    Ref.CDerOn.exit inc .part .unit (Fx.le_refl _) (fun _ _ h => h)
  exact Ref.CDerOn.acquire1 (T := thr A) (ξ := Comp.all context) (permissions false).1 .part (R := lockR.wk) (v := .var .z)
    (m := 1) (O := ∅) (F := Assn.emp) (fun h => Mode.noConfusion h) jump

theorem wholeSound :
    (scRuns (thr A)).ValidReg (after 1 one_pos (le_refl 1)) takeLock (before 1 one_pos (le_refl 1)) ∧
    V4b3f8f5b.SC.CEffRegR (after (A := A) 1 one_pos (le_refl 1)) takeLock
      (before 1 one_pos (le_refl 1)) Fx.nbOnly := by
  have h := SC.Std.CDerOn.sound_std (fun _ h => (h.1.2.2 rfl).elim)
    (fun _ h => (h.2 rfl).elim) (wholeTyped (A := A))
  exact ⟨h.1, h.2.subEff (Fx.le_iff.mpr fun π hπ => Fx.has_both.mpr ⟨hπ, Fx.has_one π⟩)⟩

end
end SSA.Vff77e904.Client

namespace SSA.Vff77e904.RAV.Atomic

open Nom Designated.RAV.Atomic SSA.RAV.Atomic
open scoped ProdAlg

-- In the atomic stage, even an unrestricted set of rules meets this guard.
theorem stageNoAcquire1 {A Fam : Type} [DecidableEq A] [Infinite A] [Nominal A Fam]
    {𝒩 : sig.ThrDes} (T : Designated.Ref.ThrModel (interp A Fam) 𝒩) :
    (aEff T).NoAcquire1 :=
  fun π _ => Fx.not_has_none π

end SSA.Vff77e904.RAV.Atomic
