module

public import Silmaril.SSA.RunEffectInvariant.Thms
public import Silmaril.SSA.RunContexts.Thms
public import Silmaril.SSA.RunEffects.DetLoop.Thms
public import Silmaril.SSA.RunEffectRules.Guards.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqExample.Thms
public import Silmaril.SSA.RunEffectRules.LabelContext.Thms
public import Silmaril.SSA.RunEffectRules.Extended.Thms
public import Silmaril.SSA.KrishnaswamiSoundRuns.Std.SoundRunsOrder.Thms

import Silmaril.Proofs.SSA.RunEffectOrder.Meaning
import Silmaril.Proofs.SSA.RunEffectOrder.Typing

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

/-- To use T4 and substitution with other equation models, it is
enough that the relation at the equation's flag implies refinement.
At a typing the two interpretations already have the same clauses. -/
theorem of_inOrder {E : Bool → SSA.SC.EqSemRuns T} (h : j.SemOrder E)
    (sub : ¬ j.IsTy → (E j.flag).InOrder) : Meaning j :=
  Proofs.of_inOrder h sub

variable {R : Bool → SSA.Ref.CRuleD16 → Prop}

/-- Interpret the additional checked rules directly in the author's
judgment. No model-wide law for deterministic composition is needed. -/
theorem extended_semOrder (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
    {Sg : Specs I.toInterpretation} {Ax : CAx T}
    (spec : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (act : 𝓔.ActValid) (d : ExtendedOn Sg 𝓔 Ax R j) :
    j.SemOrder (fun _ => SSA.SC.EqSemRuns.pool T he hi hw hl) :=
  (semOrder_iff he hi hw hl).mp (sound_extended he hi hw hl h0 spec act d)

/-- At the standard heap both flags use the same pool equality. -/
theorem standard_iff {a : CJudg (thr A) (eff A)} :
    Meaning a ↔ a.SemOrder (fun _ => poolEqRuns A) :=
  semOrder_iff SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16

/-- The conclusion of Krishnaswami's `soundOrder_std` for any choice
of enabled rules in the published calculus, without rule hypotheses. -/
theorem standard_semOrder {a : CJudg (thr A) (eff A)}
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R a) :
    a.SemOrder (fun _ => poolEqRuns A) :=
  standard_iff.mp (standard d)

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

/-- Every standard typing step preserves the author's semantic
judgment on its premises. Only total ro-inv needs an extra test.
The equation axioms are arbitrary, since this is a typing step. -/
theorem standard_typing_step {a : CJudg (thr A) (eff A)} {Ax : CAx (thr A)}
    {c : SSA.Ref.CRuleD16} {X : CJudg (thr A) (eff A) → Prop}
    (step : RunOrder.Ref.CStep (specs A).lift (eff A) Ax X c a)
    (ty : a.IsTy) (inv : c = .roInv → Guard .roInv a)
    (premises : ∀ i, X i → i.SemOrder (fun _ => poolEqRuns A)) :
    a.SemOrder (fun _ => poolEqRuns A) :=
  let test := Proofs.typing_guard (DetSeq.standard_bindLaw .det) (iter_det Heap.w1 DetLoop.standard) step ty inv
  standard_iff.mp (sound_step SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    not_blocked specs_valid (eff_actValid A) step test (fun i hi => standard_iff.mpr (premises i hi)))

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

/-- Each invocation of a label may supply its own incoming value. -/
theorem Label.semOrder_context (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
    (eq : (CJudg.eqLab (𝓔 := 𝓔) b L t v N).SemOrder (fun _ => SSA.SC.EqSemRuns.pool T he hi hw hl)) :
    RunContexts.CtxEq I.Mt T.sem (Label.ty L N) ∅ (Label.fill t) (Label.fill v) :=
  Proofs.label_context he hi hw hl h0 eq

end Context

/-- Run-valid counterpart of Krishnaswami's two standard context
theorems. The derivation may use any permitted rules at either flag. -/
theorem ctxEq_std_order {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr A).parts Γ k} {r u : CTm (thr A) Γ ξ k .reg} {P : CAssn (thr A) Γ} {b : Bool}
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (.eqReg b L r u P)) :
    RunContexts.CtxEq (model A).Mt (thr A).sem (regTy L P) ∅ (regFill r) (regFill u) :=
  RunContexts.regionEq SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    not_blocked (standard_semOrder d)

/-- The author's allocate, read, free program and direct exit with seven
are indistinguishable even in contexts typed only on runs. -/
theorem prog3_ctxEq_order :
    RunContexts.CtxEq (model A).Mt (thr A).sem (regTy lty7 (Designated.Ref.obsA (thr A) [] ⊤ ∅)) ∅
      (regFill prog3) (regFill exit7) :=
  ctxEq_std_order (RunOrder.SC.Std.prog3_eq false)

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

/-- The total premise of (G1) in the author’s judgment. -/
theorem semantic_receiver :
    (CJudg.reg (𝓔 := eff ℕ) .tot post parallel pre Fx.one).SemOrder (fun _ => poolEqRuns ℕ) :=
  Judgment.standard_iff.mp receiver

/-- At natural-number names, all enabled typing rules preserve arbitrary
semantic premises exactly when the original two-mode invariant rule
is disabled at the flag of typings. This does not restrict equations. -/
theorem typing_steps_iff (R : Bool → SSA.Ref.CRuleD16 → Prop) :
    (∀ c (a : CJudg T (eff ℕ)), R false c → a.IsTy →
      RunOrder.Ref.CStep (specs ℕ).lift (eff ℕ) (ax ℕ)
        (fun i => i.SemOrder (fun _ => poolEqRuns ℕ)) c a → a.SemOrder (fun _ => poolEqRuns ℕ)) ↔
      ¬ R false .roInv :=
  ⟨fun h ok => not_total (h .roInv (.reg .tot target parallel start (Fx.one.both Fx.one)) ok trivial
    (.roInv .tot semantic_receiver trivial inv .emp (fun _ => independent) Fx.one)).1,
    fun off _ _ ok ty step => Judgment.standard_typing_step step ty (fun e => (off (e ▸ ok)).elim) (fun _ h => h)⟩

/-- The first-segment test of the checked invariant rule rejects (G1). -/
theorem not_restores : ¬ Judgment.Restores parallel start :=
  fun ends => not_total (Judgment.total_invariant Heap.w1 ends receiver Fx.one).1

end TotalInvariant

end SSA.RunEffects
