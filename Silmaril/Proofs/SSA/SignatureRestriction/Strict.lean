module

public import Silmaril.SSA.SignatureRestriction.Strict.Defs
public import Silmaril.SSA.SignatureRestriction.Logic.Thms
public import Silmaril.SSA.SignatureTransport.Strict.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolUnifEqR.Thms

/-! Soundness of Neel Krishnaswami's guarded calculus under strict X1 restriction. -/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom Designated.Ref Designated.SC
open SSA.Ref (CRuleD16)
open SignatureTransport (Restriction)
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  {h : Sig.Hom s t} {I : Designated.Ref.Model 𝔸 C W}
  (p : Restriction h I B) (T : ThrModel I.toInterpretation (h.thr N))
  {Sg : Specs I.toInterpretation} (g : Restriction.GhostSort (h := h) T Sg.lift)

private theorem present_eq {A : s.Ty} {D : t.Ty} (e : D = h.ty A) (v : p.model.ty A) :
    p.present e v = elem (sortEq h I A e.symm) v := by
  cases e
  exact (tyElem h I.base A v).symm

private theorem strict_spec (k : s.EOp) :
    p.spec T g k = ((strictSpecs p T g).sp k).lift (p.thread T) := by
  unfold Restriction.spec strictSpecs Spec.lift
  congr 1
  · funext a v e
    erw [present_eq, present_eq, ← arg_eq h I]
    rfl
  · funext a v e x
    erw [present_eq, present_eq, present_eq, ← arg_eq h I]
    rfl

/-- The literal annotated X1 family is the SC lift of the X2 restriction. -/
theorem strict_lift : p.specs T g = (strictSpecs p T g).lift := by
  exact congrArg (fun sp => Specified.Ref.OpSpecs.mk sp (fun k => Sg.fresh (h.eop k)))
    (funext (strict_spec p T g))

/-- Every lifted primitive retains its contract and its freshness promise. -/
theorem strict_valid (hu : ∀ j, (Sg.sp j).Valid (Sg.fresh j)) (k : s.EOp) :
    ((strictSpecs p T g).sp k).Valid ((strictSpecs p T g).fresh k) := by
  exact specification_valid h I p.flip p.loc (Sg.sp (h.eop k)) (g.sort k) (g.eqn k).symm (hu (h.eop k))

variable (G : CEffAlg T) (Ay : CAx T)

/-- Reindexing grades supplies the semantic action test at the mapped argument. -/
theorem strict_reports (π : Pred) : Reports h I p.flip p.loc T (p.effects T G) G π := by
  exact fun {Δ} k v hv => ⟨h.ctx Δ, SignatureTransport.argument h k v, hv⟩

theorem strict_actValid (hg : G.ActValid) : (p.effects T G).ActValid := by
  exact actValid h I p.flip p.loc T (strict_reports p T G .ro) (strict_reports p T G .det) hg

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

include hs hg in
/-- Both typings have their full SC meaning, including effect predicates.
No premise on the outer rules is needed. -/
theorem strict_typing (inner : R false .law → (dstT).Sat dstEff G Ay false)
    {j : CJudg (p.thread T) (p.effects T G)}
    (d : Lockset.Ref.CDerOn (p.specs T g) (p.effects T G) (p.axioms T Ay) R j) :
    j.Valid srcEff ∧ ((p.annotations T).image (H := G) id j).Valid dstEff := by
  have law (r : R false .law) : (srcT).Sat srcEff (p.effects T G) (p.axioms T Ay) false :=
    innerSat h I p.flip p.loc T hE hI hW hL (fun h => h) (inner r)
  have du := p.transport T g G Ay R d
  rw [strict_lift p T g] at d
  refine ⟨?_, ?_⟩
  · exact (valid_of_innerSat h I p.flip p.loc T hE hI hW hL
      (Sg := strictSpecs p T g) (Ug := Sg)
      (fun k => specification_contract h I p.flip p.loc (Sg.sp (h.eop k)) (g.sort k) (g.eqn k).symm)
      (fun _ => id) hs (strict_reports p T G .ro) (strict_reports p T G .det) hg law d).1
  · exact Lockset.Ref.CDerOn.valid_of hE hI hW hL hs (EffGens.std hE hI hW hL hs G hg)
      dstT inner (fun _ => keepsEff_ofTEq hE hI hW hL) (fun _ => EqSem.ofTEq_detSound hE hI hW hL)
      (fun _ => EqSem.ofTEq_unif hE hI hW)
      (fun _ => EqSem.Unif.unifN (EqSem.ofTEq_unif hE hI hW)) du

local notation "srcOuter" => EqSem.pick (EqSem.pool src e₀ i₀ hW l₀) (EqSem.poolR src e₀ i₀ hW l₀)
local notation "dstOuter" => EqSem.pick (EqSem.pool T hE hI hW hL) (EqSem.poolR T hE hI hW hL)

include hs hg in
/-- X3 for all four forms of judgment. Outer equations use ordinary pools
or, if `runs` is true, pools on runs. Only the *target* must meet the
enabled rule obligations. In particular, this does not presume that all
thread laws hold on runs. -/
theorem strict_sem (runs : Bool) (inner : R false .law → (dstT).Sat dstEff G Ay false)
    (outer : R true .law → (dstOuter runs).Sat dstEff G Ay true)
    (det : R true .det → (dstOuter runs).DetSound dstEff)
    (unif : R true .fixUnif → (dstOuter runs).Unif)
    {j : CJudg (p.thread T) (p.effects T G)}
    (d : Lockset.Ref.CDerOn (p.specs T g) (p.effects T G) (p.axioms T Ay) R j) :
    j.Sem ((srcT).pick (srcOuter runs)) srcEff ∧
      ((p.annotations T).image (H := G) id j).Sem ((dstT).pick (dstOuter runs)) dstEff := by
  have du := p.transport T g G Ay R d
  have hu := Lockset.Ref.CDerOn.sound ((dstT).pick (dstOuter runs)) hE hI hW hL hs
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
      | true =>
        cases runs with
        | false => exact EqSem.pool_unifN T hE hI hW hL
        | true => exact EqSem.poolR_unifN T hE hI hW hL) du
  refine ⟨?_, hu⟩
  cases j with
  | reg | lab => exact (strict_typing p T g G Ay hE hI hW hL hs hg inner d).1
  | eqReg b L r u H =>
    cases b with
    | false => exact (innerReg_iff h I p.flip p.loc T hE hI hW L r u H).mp hu
    | true =>
      cases runs with
      | false => exact (eqReg_iff h I p.flip p.loc T hE hI hW hL L r u H).mp hu
      | true => exact (eqRegR_iff h I p.flip p.loc T hE hI hW hL L r u H).mp hu
  | eqLab b L r u H =>
    cases b with
    | false => exact (innerLab_iff h I p.flip p.loc T hE hI hW L r u H).mp hu
    | true =>
      cases runs with
      | false => exact (eqLab_iff h I p.flip p.loc T hE hI hW hL L r u H).mp hu
      | true => exact (eqLabR_iff h I p.flip p.loc T hE hI hW hL L r u H).mp hu

end SSA.SignatureRestriction.Proofs
