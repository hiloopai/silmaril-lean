module

import Silmaril.SSA.KrishnaswamiSoundIn.Thms
import Silmaril.SSA.KrishnaswamiHereditaryLaws.Conc.TotClSafety.Thms
import Silmaril.SSA.KrishnaswamiStep2.Std.SoundRunsOrderLaws.Thms
import Silmaril.SSA.KrishnaswamiStep2.Std.Le.Thms
import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.Le.Thms

/-!
# Recover the effect of a total jump through a projected label

Independent Silmaril client for [Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2* at 8360033b. See the [guide](../../../docs/ssa/ssa-v2/krishnaswami-sound-in.md).
-/

namespace SSA.SoundInClient

open Designated Designated.Ref Designated.SC Designated.SC.Std
open Nom SepAlg
open scoped ProdAlg

/-- The bridge needs no inclusion from the chosen total relation to scTot. -/
theorem partialRuns {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig}
    {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W]
    {I : Model 𝔸 𝒟 W} {T' : ThrModel I.toInterpretation 𝒩}
    {Sg : Specs I.toInterpretation} (𝒮 : Specified.Ref.Safety.Moded T' Sg.lift)
    (𝓔 : Vff77e904.Ref.CEffAlg T') (h : (𝒮.rel .part).toSafeRel = scRuns T') :
    V8360033b.Ref.Safety.Moded.ToRunsPart 𝒮 𝓔 := by
  intro j hj
  cases j with
  | reg μ L r P ε =>
    cases μ with
    | part => change (scRuns T').ValidReg L r P; rw [← h]; exact hj
    | tot => exact hj
  | lab μ L t M =>
    cases μ with
    | part => change (scRuns T').ValidLab L t M; rw [← h]; exact hj
    | tot => exact hj
  | eqReg b L r r' P =>
    change (scRuns T').ValidReg L r P ∧ (scRuns T').ValidReg L r' P
    rw [← h]; exact hj
  | eqLab b L t t' M =>
    change (scRuns T').ValidLab L t M ∧ (scRuns T').ValidLab L t' M
    rw [← h]; exact hj

noncomputable section

private abbrev T := thr ℕ
private abbrev alg := Vff77e904.SC.Std.eff ℕ
private abbrev k : SSA.Std.sigD16.LTy := .arr .unit
private abbrev out : LTyR T.parts [] k := .arr .unit .top Fx.one
private abbrev entry : CTm T [] .nil k (.lab k) := .stoup
private abbrev first := CTm.fst (CTm.pair entry entry)
private abbrev jump : CTm T [] .nil k .reg := .app first .unit
private abbrev ret : CTm T [] .nil k .reg := .app entry .unit
private abbrev pre : CAssn T [] := Assn.top.subst .unit
private abbrev rules (_ : Bool) (c : SSA.Ref.CRuleD16) := c ≠ .fixUnif ∧ c ≠ .roInv
private abbrev Der := Va743ddf4.Ref.CDerOn (specs ℕ).lift alg (ax ℕ) rules
private abbrev J : Vff77e904.Ref.CJudg T alg := .reg .tot out jump pre Fx.one

private theorem label (μ : Mode) : Der (.lab μ out entry out) := .stoup (by decide) μ

private theorem left (μ : Mode) : Der (.lab μ out first out) :=
  .fst (by decide) μ (.pair (by decide) μ (label μ) (label μ))

private theorem direct (μ : Mode) : Der (.reg μ out ret pre Fx.one) :=
  .app (by decide) μ (label μ) .unit (Fx.le_refl _)

-- Build the ghost choice premise of det using the standard flip law.
private theorem choiceEq (b : Bool) : Der (.eqReg b out (CTm.choice jump ret) ret pre) := by
  have H : Vff77e904.Ref.ChoiceRules (specs ℕ).lift alg (ax ℕ) rules b := by
    apply Vff77e904.SC.Std.choiceRules <;> simp [rules]
  have eq : Der (.eqLab b out first entry out) :=
    .andBeta1 (by simp [rules]) (left .part) (label .part)
  exact Va743ddf4.Ref.CDerOn.le_of_eq H (direct .part) (.congApp (by simp [rules]) eq .unit)

private theorem recovered (b : Bool) : Der J := by
  have part : Der (.reg .part out jump pre Fx.one) :=
    .app (by decide) .part (left .part) .unit (Fx.le_refl _)
  have eq : Der (.eqReg b out jump ret pre) :=
    .det (by simp [rules]) part trivial (direct .tot) trivial trivial (choiceEq b)
  have weak : Der (.reg .tot out jump pre Fx.none) :=
    .app (by decide) .tot (left .tot) .unit (Fx.le_none _)
  exact .eqEffectReg (by simp [rules]) .tot weak eq (direct .part)

theorem input (q : LPart ℕ (Heap ℕ) T.Fml) : q ∈ pre.sat .unit ∧ ¬ Fx.none.det ∧ Fx.one.det :=
  ⟨trivial, id, trivial⟩

private abbrev E (_ : Bool) := poolEqRuns ℕ
private theorem laws (b) (_ : rules b .law) : Vff77e904.SC.EqSemRuns.SatOrder (E b) alg (ax ℕ) b :=
  Vff77e904.SC.Std.satOrder_std_laws b
private theorem order (b) (_ : rules b .eqEffectReg ∨ rules b .eqEffectLab) : (E b).InOrder :=
  SSA.SC.EqSemRuns.pool_inOrder SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
private theorem det (b) (_ : rules b .det) : V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b) :=
  V4b3f8f5b.SC.Std.detSoundOrder
private theorem unif (b) (h : rules b .fixUnif) : (E b).Unif := (h.1 rfl).elim
private theorem unifN (b) (_ : rules b .fixUnifN) : (E b).UnifN :=
  SSA.SC.EqSemRuns.pool_unifN T SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16

theorem sc (b : Bool) : CValidRegT out jump pre ∧ V4b3f8f5b.SC.CEffRegR out jump pre Fx.one :=
  V8360033b.Ref.CDerOn.sound E SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    specs_valid (Vff77e904.SC.Std.eff_actValid ℕ) not_blocked laws order det unif unifN (recovered b)

theorem byThread (b : Bool) : J.SemIn (Specified.Ref.raSafety (RAV.overT ℕ) specs_valid) E :=
  V8360033b.Ref.CDerOn.sound_ra_byThread (RAV.overT ℕ) E specs_valid (Vff77e904.SC.Std.eff_actValid ℕ)
    not_blocked laws order det unif unifN (fun _ h => h.2 rfl) (recovered b)

theorem erased (b : Bool) : J.SemIn (V63e9a0d7.Ref.raRunsSafety (RAV.overT ℕ) specs_valid) E :=
  V8360033b.Ref.CDerOn.sound_ra (RAV.overT ℕ) E specs_valid (Vff77e904.SC.Std.eff_actValid ℕ)
    not_blocked laws order det unif unifN (recovered b)

-- Keep partial read-only invariance enabled. Only the two new total-premise
-- obligations and unrestricted uniformity are excluded in this application.
private abbrev basic (_ : Bool) (c : SSA.Ref.CRuleD16) :=
  c ≠ .law ∧ c ≠ .det ∧ c ≠ .fixUnif

theorem chosenTotal (𝒮 : Specified.Ref.Safety.Moded T (specs ℕ).lift)
    (hp : (𝒮.rel .part).toSafeRel = scRuns T) :
    (𝒮.rel .tot).toSafeRel.ValidReg out jump pre ∧ V4b3f8f5b.SC.CEffRegR out jump pre Fx.one := by
  have d : Va743ddf4.Ref.CDerOn (specs ℕ).lift alg (ax ℕ) basic J :=
    .app (by decide) .tot (.fst (by decide) .tot
      (.pair (by decide) .tot (.stoup (by decide) .tot) (.stoup (by decide) .tot))) .unit (Fx.le_refl _)
  have hr : V4b3f8f5b.Ref.SafeRel.RoInvAtR (𝒮.rel .part).toSafeRel .part := by
    rw [hp]
    exact V4b3f8f5b.Ref.scRuns_roInvAtR Heap.w1
  exact V8360033b.Ref.CDerOn.soundIn 𝒮 E (R := basic)
    SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    specs_valid (Vff77e904.SC.Std.eff_actValid ℕ) not_blocked
    (fun _ h => (h.1 rfl).elim) (fun b _ => order b (by simp [rules]))
    (fun _ h => (h.2.1 rfl).elim) (fun _ h => (h.2.2 rfl).elim)
    (fun b _ => unifN b (by simp [rules])) (fun _ _ => hr) (partialRuns 𝒮 alg hp) d

-- The induction itself uses hereditary safety at every total premise.
theorem hereditaryJump :
    (SSA.Ref.scTotCl T).ValidReg out jump pre ∧ V4b3f8f5b.SC.CEffRegR out jump pre Fx.one :=
  chosenTotal (SSA.Ref.scRunsTotClSafety SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
    SSA.Std.localActD16 specs_valid) rfl

end
end SSA.SoundInClient
