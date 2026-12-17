module

public import Silmaril.SSA.SignatureRestriction.RunOrder.Laws.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolHolesR.Thms

/-! The strict X1 morphism in the revised calculus and its interpretation in both models. -/

public section

namespace SSA.SignatureRestriction.Revised.Proofs

open Nom Designated.Ref Designated.SC
open SSA.Ref (CRuleD16)
open SignatureTransport (Restriction)
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  {h : Sig.Hom s t} {I : Designated.Ref.Model 𝔸 C W}
  (p : Restriction h I B) (T : ThrModel I.toInterpretation (h.thr N))

variable {Sg : Specs I.toInterpretation} (g : Restriction.GhostSort (h := h) T Sg.lift)
  (G : CEffAlg T) (Ay : CAx T)

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hs : ∀ j, (Sg.sp j).Valid (Sg.fresh j)) (hg : G.ActValid)
  {R : Bool → CRuleD16 → Prop}

local notation "e₀" => equivariant h I p.flip p.loc hE
local notation "i₀" => noInvent h I p.flip p.loc hI
local notation "l₀" => localActions h I p.flip p.loc hL
local notation "src" => p.thread T
local notation "srcEff" => EffSem.std e₀ i₀ hW l₀
local notation "dstEff" => EffSem.std hE hI hW hL
local notation "srcT" => EqSem.ofTEq src e₀ i₀ hW
local notation "dstT" => EqSem.ofTEq T hE hI hW

local notation "srcR" => EqSem.poolR src e₀ i₀ hW l₀
local notation "dstR" => EqSem.poolR T hE hI hW hL
local notation "a" => p.annotations T

include hs hg in
/-- Both typings have their full SC meaning, including effect predicates.
No premise on the outer rules is needed. -/
theorem strict_typing (inner : R false .law → (dstT).SatRun dstEff G Ay false)
    {j : CJudg (p.thread T) (p.effects T G)}
    (d : RunOrder.Ref.CDerOn (p.specs T g) (p.effects T G) (p.axioms T Ay) R j) :
    j.Valid srcEff ∧ ((p.annotations T).image (H := G) id j).Valid dstEff := by
  exact SignatureRestriction.strict_typing p T g G Ay hE hI hW hL hs hg
    (fun e => RunOrder.Ref.satRun_inner_iff.mp (inner e)) d.toHistorical

include hs hg in
/-- X3 for the revised calculus with the order on runs. Only the target
has to discharge the enabled rules. In particular there is no premise
about exchanging acquisitions, nor any separate (I0) premise. -/
theorem strict_sem (inner : R false .law → (dstT).SatRun dstEff G Ay false)
    (outer : R true .law → (dstR).SatRun dstEff G Ay true)
    (det : R true .det → (dstR).DetSound dstEff)
    (unif : R true .fixUnif → (dstR).Unif)
    {j : CJudg (p.thread T) (p.effects T G)}
    (d : RunOrder.Ref.CDerOn (p.specs T g) (p.effects T G) (p.axioms T Ay) R j) :
    j.Sem ((srcT).pick (srcR)) srcEff ∧
      ((p.annotations T).image (H := G) id j).Sem ((dstT).pick (dstR)) dstEff := by
  have du := p.transportRun T g G Ay R d
  have hu := RunOrder.Ref.CDerOn.sound ((dstT).pick (dstR)) hE hI hW hL hs
    (EffGens.std hE hI hW hL hs G hg)
    (fun b => by cases b <;> assumption)
    (fun _ => keepsEff_ofTEq hE hI hW hL)
    (fun b => by
      cases b with
      | false => exact fun _ => EqSem.ofTEq_detSound hE hI hW hL
      | true => exact det)
    (fun b => by
      cases b with
      | false => exact fun _ => EqSem.ofTEq_unif hE hI hW
      | true => exact unif)
    (fun b _ => by
      cases b with
      | false => exact EqSem.Unif.unifN (EqSem.ofTEq_unif hE hI hW)
      | true => exact EqSem.poolR_unifN T hE hI hW hL) du
  refine ⟨?_, hu⟩
  cases j with
  | reg | lab => exact (strict_typing p T g G Ay hE hI hW hL hs hg inner d).1
  | eqReg b L r u H =>
    cases b with
    | false => exact (innerReg_iff h I p.flip p.loc T hE hI hW L r u H).mp hu
    | true => exact (eqRegR_iff h I p.flip p.loc T hE hI hW hL L r u H).mp hu
  | eqLab b L r u H =>
    cases b with
    | false => exact (innerLab_iff h I p.flip p.loc T hE hI hW L r u H).mp hu
    | true => exact (eqLabR_iff h I p.flip p.loc T hE hI hW hL L r u H).mp hu

end SSA.SignatureRestriction.Revised.Proofs
