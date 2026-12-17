module

public import Silmaril.SSA.SignatureRestriction.Strict.Defs
public import Silmaril.SSA.SignatureRestriction.Logic.Thms
public import Silmaril.SSA.SignatureTransport.Strict.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolUnifEqR.Thms
import Silmaril.Proofs.SSA.SignatureRestriction.Strict

/-! Soundness of Neel Krishnaswami's guarded calculus under strict X1 restriction. -/

public section

namespace SSA.SignatureRestriction

open Nom Designated.Ref Designated.SC
open SSA.Ref (CRuleD16)
open SignatureTransport (Restriction)
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  {h : Sig.Hom s t} {I : Designated.Ref.Model 𝔸 C W}
  (p : Restriction h I B) (T : ThrModel I.toInterpretation (h.thr N))
  {Sg : Specs I.toInterpretation} (g : Restriction.GhostSort (h := h) T Sg.lift)

/-- The literal annotated X1 family is the SC lift of the X2 restriction. -/
theorem strict_lift : p.specs T g = (strictSpecs p T g).lift :=
  Proofs.strict_lift p T g

/-- Every lifted primitive retains its contract and its freshness promise. -/
theorem strict_valid (hu : ∀ j, (Sg.sp j).Valid (Sg.fresh j)) (k : s.EOp) :
    ((strictSpecs p T g).sp k).Valid ((strictSpecs p T g).fresh k) :=
  Proofs.strict_valid p T g hu k

variable (G : CEffAlg T) (Ay : CAx T)

/-- Reindexing grades supplies the semantic action test at the mapped argument. -/
theorem strict_reports (π : Pred) : Reports h I p.flip p.loc T (p.effects T G) G π :=
  Proofs.strict_reports p T G π

theorem strict_actValid (hg : G.ActValid) : (p.effects T G).ActValid :=
  Proofs.strict_actValid p T G hg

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
    j.Valid srcEff ∧ ((p.annotations T).image (H := G) id j).Valid dstEff :=
  Proofs.strict_typing p T g G Ay hE hI hW hL hs hg inner d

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
      ((p.annotations T).image (H := G) id j).Sem ((dstT).pick (dstOuter runs)) dstEff :=
  Proofs.strict_sem p T g G Ay hE hI hW hL hs hg runs inner outer det unif d

end SSA.SignatureRestriction
