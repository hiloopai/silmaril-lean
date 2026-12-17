module

import Silmaril.SSA.KrishnaswamiEqEffect.Thms

/-!
# Clients of Neel Krishnaswami's selectable effect transfer

The index example distinguishes two flags. It makes no semantic
unsoundness claim. The closed clients at `48b69ab8` exclude only full uniformity.
-/

namespace SSA.Va743ddf4.Client

open Designated Designated.Ref Designated.SC Designated.SC.Std
open Nom SepAlg
open scoped ProdAlg

section Derivation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes}
  {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W] {I : Interpretation 𝔸 𝒟 W}
  {T : ThrModel I 𝒩} {𝒪 : Specified.Ref.OpSpecs T} {𝓔 : Ref.CEffAlg T} {Ax : CAx T}
  {R : Bool → SSA.Ref.CRuleD16 → Prop}

/-- A derivation at the previous pin is still derivable with the same rules. -/
theorem promote {j : Ref.CJudg T 𝓔} (h : V60339516.Ref.CDerOn 𝒪 𝓔 Ax R j) :
    Ref.CDerOn 𝒪 𝓔 Ax R j := by
  induction h <;> (rule_by_tag SSA.Va743ddf4.Ref.CDerOn <;> assumption)

variable {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}

/-- A counterexample to replacing the step index by the conclusion's flag. -/
theorem regionIndex (L : LTyR T.parts Γ l) (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) (ε : 𝓔.E Γ) :
    ∃ j, Ref.CStep 𝒪 𝓔 Ax (fun _ => True) .eqEffectReg true j ∧ j.flag ≠ true :=
  ⟨.reg .part L r P ε,
    .eqEffectReg (r' := r) (ε₀ := ε) .part trivial trivial trivial, Bool.noConfusion⟩

theorem labelIndex (L : LTyR T.parts Γ l) (t : CTm T Γ ξ l (.lab k)) (M : LTyR T.parts Γ k) :
    ∃ j, Ref.CStep 𝒪 𝓔 Ax (fun _ => True) .eqEffectLab true j ∧ j.flag ≠ true :=
  ⟨.lab .part L t M,
    .eqEffectLab (t' := t) (M₀ := M) .part trivial rfl trivial trivial, Bool.noConfusion⟩

/-- Adding equality rules preserves the exclusion of both transfers at every flag. -/
theorem excludeTransfers (h : ∀ b, ¬ R b .eqEffectReg) (h' : ∀ b, ¬ R b .eqEffectLab) (b : Bool) :
    ¬ Ref.CRule.WithEq R b .eqEffectReg ∧ ¬ Ref.CRule.WithEq R b .eqEffectLab :=
  Ref.CRule.WithEq.noEqEffect h h' b

theorem guardAllowsFalse :
    Ref.CRule.EqEffFalse false .eqEffectReg ∧ Ref.CRule.EqEffFalse false .eqEffectLab ∧
      ¬ Ref.CRule.EqEffFalse true .eqEffectReg ∧ ¬ Ref.CRule.EqEffFalse true .eqEffectLab :=
  ⟨.inl rfl, .inl rfl, Ref.CRule.EqEffFalse.noTrue⟩

end Derivation

noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ}
  {k : SSA.Std.sigD16.LTy} {L : LTyR (thr A).parts Γ k} {P : CAssn (thr A) Γ}
  {r s : CTm (thr A) Γ ξ k .reg} {ε₀ ε : (Vff77e904.SC.Std.eff A).E Γ}
  {R : Bool → SSA.Ref.CRuleD16 → Prop}

abbrev Der (R : Bool → SSA.Ref.CRuleD16 → Prop) :=
  Ref.CDerOn (specs A).lift (Vff77e904.SC.Std.eff A) (ax A) R

/-- Apply a true-flag transfer and use both order-on-runs endpoints. -/
theorem transferRuns (hU : ∀ b, R b .fixUnif → (poolEqRuns A).Unif)
    (hc : R true .eqEffectReg) (d : Der R (.reg .part L r P ε₀))
    (e : Der R (.eqReg true L r s P)) (d' : Der R (.reg .part L s P ε)) :
    ((scRuns (thr A)).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P ((Vff77e904.SC.Std.eff A).fx ε)) ∧
    (Vff77e904.Ref.CJudg.reg (𝓔 := Vff77e904.SC.Std.eff A) .part L r P ε).SemIn
      (V63e9a0d7.Ref.raRunsSafety (SSA.RAV.overT A) specs_valid) (fun _ => poolEqRuns A) := by
  have h : Der R (.reg .part L r P ε) := .eqEffectReg hc .part d e d'
  exact ⟨SC.Std.CDerOn.reg_std hU h, RAV.sound_ra_std hU h⟩

theorem runContext (hU : ∀ b, R b .fixUnif → (poolEqRuns A).Unif)
    {b : Bool} (e : Der R (.eqReg b L r s P)) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (SSA.Std.modelD16 A).Mt (thr A).sem
      (regTy L P) ∅ (regFill r) (regFill s) :=
  SC.Std.CEq.ctxEq_std hU e

theorem segmentContext (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq A).DetSound (effSem A))
    (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq A).Unif)
    (e : Der R (.eqReg true L r s P)) :
    SSA.Pool.Fill.CtxEqRev (SSA.Std.modelD16 A).Mt (thr A).sem
      (regTy L P) ∅ (regFill r) (regFill s) :=
  SC.Std.CEq.ctxEq_std_seg hA1 hEE hDet hU e

/-- The inner equation and the surrounding typed context can have separate guards. -/
theorem typedContext {S : Bool → SSA.Ref.CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hA1' : ∀ b, ¬ S b .acquire1)
    (hEE' : ¬ S true .eqEffectReg ∧ ¬ S true .eqEffectLab)
    (e : Der R (.eqReg false L r s P))
    {Δ : Ctx SSA.Std.sigD16} {ζ : Comp Δ} {l : SSA.Std.sigD16.LTy}
    {M : LTyR (thr A).parts Δ l} {Q : CAssn (thr A) Δ}
    {C : CCtx (thr A) Γ ξ k Δ ζ l .reg}
    (hC : Ref.CCtxDer (specs A).lift (Vff77e904.SC.Std.eff A) (ax A) S L P (.reg M C Q)) :
    TEqAt M (C.plug r) (C.plug s) Q :=
  SC.Std.CEq.teqAt_ctx_std_inner hA1 hEE hA1' hEE' e hC

/-- Transfer the total region and label conclusions to hereditary validity. -/
theorem totalClosure (hU : ∀ b, R b .fixUnif → (poolEqRuns A).Unif)
    {l : SSA.Std.sigD16.LTy} {t : CTm (thr A) Γ ξ k (.lab l)} {M : LTyR (thr A).parts Γ l}
    (hr : Der R (.reg .tot L r P ε)) (ht : Der R (.lab .tot L t M)) :
    (SSA.Ref.scTotCl (thr A)).ValidReg L r P ∧ (SSA.Ref.scTotCl (thr A)).ValidLab L t M :=
  ⟨SC.Std.CDerOn.totCl_std hU hr, SC.Std.CDerOn.totCl_std_lab hU ht⟩

/-- Krishnaswami’s lock example separates the pool preorder from term equality. -/
theorem lockSeparation :
    CEqReg (RunOrder.SC.Std.poolEq A) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top ∧
      ¬ CEqReg (teqEq A) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top :=
  SC.Std.lockL_le_pool_not_teq

end

section Closed

open scoped Pointwise

/-- Leave every rule except full uniformity enabled at both flags. -/
def allowed (_ : Bool) (rule : SSA.Ref.CRuleD16) : Prop := rule ≠ .fixUnif

theorem allowedAt (b : Bool) :
    allowed b .roInv ∧ allowed b .eqEffectReg ∧ allowed b .eqEffectLab ∧ allowed b .fixUnifN :=
  by simp [allowed]

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
  {r r' : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : (Vff77e904.SC.Std.eff 𝔸).E []}
  {Pre : Set (Heap 𝔸)}

open Designated.RAV SSA.RAV in
theorem partialRA
    (h : Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) allowed
      (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).toErasure.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  RAV.run_triple_std_noUnif (fun _ h => h rfl) h hPre

theorem totalSC {b : Bool} {L : LTyR (thr 𝔸).parts [] (.arr A)}
    (heq : Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) allowed (.eqReg b L r r' P))
    (ht : Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) allowed
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r' P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (model 𝔸).Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  SC.Std.CDerOn.run_tripleTotal_below_std_noUnif (fun _ h => h rfl) heq ht hPre

end Closed

end SSA.Va743ddf4.Client

public section

namespace SSA.Va743ddf4.Client.Generator

inductive Test : Bool → Prop where
  | plain : Test true
  | via (b : Bool) : Test b → Test false

abbrev flag (b : Bool) := b

derive_rule_set Test as Rule, On at flag with via
derive_rule_step Test as Rule, Step at flag with via

theorem usePremise : On (fun b _ => b = true) false :=
  .via true rfl (.plain rfl)

theorem indexPremise : Step (fun b => b = true) .via true false :=
  .via true rfl

derive_rule_set Test as PlainRule, PlainOn at flag
derive_rule_step Test as PlainRule, PlainStep at flag

/-- The exception puts permission after the quantified premise flag. -/
theorem selectedRule :
    ∀ {rules : Bool → Rule → Prop} (b : Bool), rules b .via → On rules b → On rules false :=
  @On.via

theorem selectedStep :
    ∀ {X : Bool → Prop} (b : Bool), X b → Step X .via b false :=
  @Step.via

/-- The earlier command checks permission at the fixed conclusion flag first. -/
theorem plainRule :
    ∀ {rules : Bool → PlainRule → Prop}, rules false .via → ∀ b, PlainOn rules b → PlainOn rules false :=
  @PlainOn.via

theorem plainStep :
    ∀ {X : Bool → Prop} (b : Bool), X b → PlainStep X .via false false :=
  @PlainStep.via

end SSA.Va743ddf4.Client.Generator
