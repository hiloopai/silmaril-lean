module

public import Silmaril.SSA.RunEffectInvariant.Thms
public import Silmaril.SSA.RunCong.Closed.Thms
public import Silmaril.SSA.RunEffectRules.LabelContext.Thms
public import Silmaril.SSA.KrishnaswamiSoundRuns.Std.SoundRunsOrder.Thms

import Silmaril.Proofs.SSA.RunEffectOrder.Meaning

/-! Neel Krishnaswami's simultaneous SC judgment at `91606423ed9193770e48350c67aa21fd6071f21c`.
These Silmaril corollaries use his frozen rule syntax and the SC heap. -/

public section

namespace SSA.RunEffects

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom
open scoped ProdAlg

namespace Judgment

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {𝓔 : CEffAlg T} {j : CJudg T 𝓔}

/-- Silmaril’s `Meaning` and Krishnaswami’s `SemOrder` agree at every judgment, including both
flags of an equation. No assumption about primitive laws is needed. -/
theorem semOrder_iff (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a) :
    Meaning j ↔ j.SemOrder (fun _ => SSA.SC.EqSemRuns.pool T he hi hw hl) :=
  Proofs.semOrder_iff he hi hw hl

variable {R : Bool → SSA.Ref.CRuleD16 → Prop}

/-- The conclusion of Krishnaswami's `soundOrder_std` for any choice
of enabled rules in the published calculus, without rule hypotheses. -/
theorem standard_semOrder {a : CJudg (thr A) (eff A)}
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R a) :
    a.SemOrder (fun _ => poolEqRuns A) :=
  (semOrder_iff SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16).mp (standard d)

theorem standard_semOrder_all {a : CJudg (thr A) (eff A)}
    (d : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) a) :
    a.SemOrder (fun _ => poolEqRuns A) :=
  standard_semOrder d.toOn

/-- Region and label equations have the same interpretation at either flag. -/
theorem standard_holdsRuns {b : Bool} {a : CEqJ (thr A)}
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (a.judg b)) :
    a.HoldsRuns (poolEqRuns A) := by
  have eq := standard_semOrder d
  cases a <;> exact eq

section Context

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {r u : CTm T Γ ξ l .reg} {b : Bool}

variable {H : LTyR T.parts Γ l} {k : S.LTy} {N : LTyR T.parts Γ k}
  {t v : CTm T Γ ξ l (.lab k)}

/-- Partial subsumption at a possibly different output stoup. No
derivation of either typing is required. -/
theorem semOrder_reg_iff (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a) {ε : 𝓔.E Γ}
    (eq : (CJudg.eqReg (𝓔 := 𝓔) b H r u P).SemOrder (fun _ => SSA.SC.EqSemRuns.pool T he hi hw hl)) :
    (CJudg.reg (𝓔 := 𝓔) .part L r P ε).SemOrder (fun _ => SSA.SC.EqSemRuns.pool T he hi hw hl) ↔
      (CJudg.reg (𝓔 := 𝓔) .part L u P ε).SemOrder (fun _ => SSA.SC.EqSemRuns.pool T he hi hw hl) :=
  Reserved.Reg.author_iff.symm.trans ((reg_iff hw eq).trans Reserved.Reg.author_iff)

/-- At a label the incoming value still selects the effects. -/
theorem semOrder_lab_iff (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
    (eq : (CJudg.eqLab (𝓔 := 𝓔) b H t v N).SemOrder (fun _ => SSA.SC.EqSemRuns.pool T he hi hw hl)) :
    (CJudg.lab (𝓔 := 𝓔) .part L t N).SemOrder (fun _ => SSA.SC.EqSemRuns.pool T he hi hw hl) ↔
      (CJudg.lab (𝓔 := 𝓔) .part L v N).SemOrder (fun _ => SSA.SC.EqSemRuns.pool T he hi hw hl) :=
  Reserved.Lab.author_iff.symm.trans ((lab_iff hw eq).trans Reserved.Lab.author_iff)

/-- Both flags in the author's new judgment yield the same closed
observations in any program of the grammar typed on runs. Only the
owned state and the surrounding frame have to compose. -/
theorem semOrder_context (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
    (eq : (CJudg.eqReg (𝓔 := 𝓔) b L r u P).SemOrder (fun _ => SSA.SC.EqSemRuns.pool T he hi hw hl))
    {X : Type} [Nominal A X] {Φ : Pool.Fill A I.sig T.Fml (regHoles I Γ l) → T.Tr X}
    {Q : Finset A → Set (X × Part A W T.Fml)} {D : Finset A} {h g w : W}
    (prog : Pool.HoledRuns I.Mt T.sem (regTy L P) Φ Q (fun _ => ∅) D (h, SepAlg.emp))
    (frame : SepAlg.Join h g w) :
    I.Mt.withSched.outPlus (run (St.init (Φ (regFill r)).forget)) w =
      I.Mt.withSched.outPlus (run (St.init (Φ (regFill u)).forget)) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Φ (regFill r)).forget)) w :=
  let e := PoolRelRuns.Reg.holed_runs eq hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
    (Model.mt_noInvent hi hw) prog
  Pool.EquivRet.outPlus_closed_runs (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
    (Model.mt_not_blocked h0) e.equiv frame

/-- The corresponding closed observation for a label equation.
Each invocation may supply its own incoming value. -/
theorem Label.semOrder_context (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
    (eq : (CJudg.eqLab (𝓔 := 𝓔) b L t v N).SemOrder (fun _ => SSA.SC.EqSemRuns.pool T he hi hw hl))
    {X : Type} [Nominal A X] {Φ : Pool.Fill A I.sig T.Fml (Label.holes I Γ k l) → T.Tr X}
    {Q : Finset A → Set (X × Part A W T.Fml)} {D : Finset A} {h g w : W}
    (prog : Pool.HoledRuns I.Mt T.sem (Label.ty L N) Φ Q (fun _ => ∅) D (h, SepAlg.emp))
    (frame : SepAlg.Join h g w) :
    I.Mt.withSched.outPlus (run (St.init (Φ (Label.fill t)).forget)) w =
      I.Mt.withSched.outPlus (run (St.init (Φ (Label.fill v)).forget)) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Φ (Label.fill t)).forget)) w :=
  Pool.EquivRet.outPlus_closed_runs (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
    (Model.mt_not_blocked h0) (Label.holed he hi hw hl eq prog).equiv frame

end Context

end Judgment

namespace TotalInvariant

/-- The author's total invariant hypothesis is false on this standard heap. -/
theorem not_roInvAtR : ¬ (scTot T).RoInvAtR .tot :=
  fun law => not_total (law receiver.1 counterexample.2.1 trivial (fun _ => independent) Fx.one)

/-- The historical partial safety relation also fails this test. -/
theorem not_threadwise_roInvAtR : ¬ (scPart T).RoInvAtR .part :=
  fun law => not_threadwise (law (CValidRegT.forget receiver.1) counterexample.2.1 trivial
    (fun _ => independent) Fx.one)

/-- At natural-number names the premise `hRoT` of `soundOrder_std`
is equivalent to excluding the rule at both flags. -/
theorem roInv_condition_iff (R : Bool → SSA.Ref.CRuleD16 → Prop) :
    (∀ b, R b .roInv → (scTot T).RoInvAtR .tot) ↔ ∀ b, ¬ R b .roInv :=
  ⟨fun h b ok => not_roInvAtR (h b ok), fun h b ok => (h b ok).elim⟩

/-- Any extension retaining the published derivations, allowing outer
total transfer and keeping the original invariant step derives a false
judgment. Transfer need only be allowed at the displayed input and output. -/
theorem unsound_extension {J : CJudg T (eff ℕ) → Prop}
    (base : ∀ {a}, Der a → J a)
    (transfer : ∀ {r u : CTm T Γ (Comp.all Γ) K .reg} {δ ε : Fx},
      J (.reg .tot post r pre δ) → J (.eqReg true post r u pre) →
      J (.reg .part post u pre ε) → J (.reg .tot post r pre ε))
    (rule : ∀ {a}, RunOrder.Ref.CStep (specs ℕ).lift (eff ℕ) (ax ℕ) J .roInv a → J a) :
    J (.reg .tot target parallel start (Fx.one.both Fx.one)) ∧
      ¬ (CJudg.reg (𝓔 := eff ℕ) .tot target parallel start (Fx.one.both Fx.one)).SemOrder
        (fun _ => poolEqRuns ℕ) :=
  ⟨rule (.roInv .tot (transfer (base typed) (base equation) (base linear)) trivial inv .emp
    (fun _ => independent) Fx.one), fun h => not_total h.1⟩

end TotalInvariant

end SSA.RunEffects
