module

import Silmaril.SSA.KrishnaswamiClosedRuns.Std.SoundRunsOrderLaws.Thms

/-! Separate the two remaining rule guards in Neel Krishnaswami's standard soundness theorem. -/

namespace SSA.V4b3f8f5b.SC.SoundOrderConvClient

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {R : Bool → CRuleD16 → Prop}

-- Exercise the author's exact conditional theorem. No law or det rule is excluded.
example (hC : Pool.DetConv (model A).Mt (thr A).sem)
    (hU : ∀ b, R b .fixUnif → (poolEqRuns A).Unif)
    (hRoT : ∀ b, R b .roInv → Ref.SafeRel.RoInvAtR (scTot (thr A)) .tot)
    {j : CJudg (thr A) (eff A)}
    (h : SSA.RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R j) :
    Ref.CJudg.SemOrder (fun _ => poolEqRuns A) j :=
  Std.CDerOn.soundOrder_std_laws_ofConv hC hU hRoT h

-- An equation at either flag. The full uniformity premise is still explicit.
example (hU : ∀ b, R b .fixUnif → (poolEqRuns A).Unif) (noRo : ∀ b, ¬ R b .roInv)
    {b : Bool} {j : CEqJ (thr A)}
    (h : SSA.RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (j.judg b)) :
    j.HoldsRuns (poolEqRuns A) :=
  Std.CEq.sound_std_order_ofUnif_ofRoInv hU (fun b enabled => (noRo b enabled).elim) h

-- Both guards are vacuous in this explicit fragment. Keep every other rule.
private def rules (_ : Bool) (k : CRuleD16) : Prop := k ≠ .fixUnif ∧ k ≠ .roInv

example (b : Bool) : rules b .det ∧ rules b .law ∧ rules b .fixUnifN ∧
    rules b .eqEffectReg ∧ rules b .eqEffectLab := by
  simp [rules]

example {j : CJudg (thr A) (eff A)}
    (h : SSA.RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) rules j) :
    Ref.CJudg.SemOrder (fun _ => poolEqRuns A) j :=
  Std.CDerOn.soundOrder_std_of_noFixUnif_of_noRoInv
    (fun _ enabled => enabled.1 rfl) (fun _ enabled => enabled.2 rfl) h

example {b : Bool} {j : CEqJ (thr A)}
    (h : SSA.RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) rules (j.judg b)) :
    j.HoldsRuns (poolEqRuns A) :=
  Std.CEq.sound_std_order_of_noFixUnif_of_noRoInv
    (fun _ enabled => enabled.1 rfl) (fun _ enabled => enabled.2 rfl) h

-- Build the det derivation from its actual two typings, tag tests and
-- choice-absorption equation. Neither endpoint needs a separate validity proof.
example {b : Bool} {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy}
    {L : LTyR (thr A).parts Γ l} {P : CAssn (thr A) Γ} {r d : CTm (thr A) Γ ξ l .reg}
    {ε δ : (eff A).E Γ}
    (hr : SSA.RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) rules (.reg .part L r P ε))
    (nr : (eff A).pred .nb ε)
    (hd : SSA.RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) rules (.reg .tot L d P δ))
    (det : (eff A).pred .det δ) (nd : (eff A).pred .nb δ)
    (absorb : SSA.RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) rules
      (.eqReg b L (CTm.choice r d) d P)) :
    CEqRegRuns (poolEqRuns A) L r d P := by
  have enabled : rules b .det := by simp [rules]
  have derive := SSA.RunOrder.Ref.CDerOn.det enabled hr nr hd det nd absorb
  exact Std.CEq.sound_std_order_of_noFixUnif_of_noRoInv (j := .reg L r d P)
    (fun _ h => h.1 rfl) (fun _ h => h.2 rfl) derive

end SSA.V4b3f8f5b.SC.SoundOrderConvClient
