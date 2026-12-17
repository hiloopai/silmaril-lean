module

public import Silmaril.SSA.SignatureRestriction.RunOrder.Laws.Thms
public import Silmaril.SSA.SignatureRestriction.Effects.Typed.Thms

/-! The semantic route of X2–X4 in Neel Krishnaswami's revised calculus. -/

public section

namespace SSA.SignatureRestriction.Revised.Proofs

open Nom Designated.Ref Designated.SC
open SignatureTransport (Restriction)
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  {h : Sig.Hom s t} {I : Designated.Ref.Model 𝔸 C W}
  (p : Restriction h I B) (T : ThrModel I.toInterpretation (h.thr N))

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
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

variable {E : CEffAlg (p.thread T)} {G : CEffAlg T}
  {Ax : CAx (p.thread T)} {Ay : CAx T}

variable (u : ∀ {Γ : Ctx s}, E.E Γ → G.E (h.ctx Γ))
  (bd : ∀ {Γ : Ctx s} (ε : E.E Γ), (E.fx ε).le (G.fx (u ε)))

include bd in
/-- Preserve both modes, including standard effects, for any grade map
whose image asks for no additional effect predicate. No derivation is needed. -/
theorem valid {j : CJudg (p.thread T) E} (hj : j.Valid srcEff) :
    ((a).image u j).Valid dstEff := by
  refine ⟨(judgment_safe_iff h I p.flip p.loc T u j).mpr hj.1, ?_⟩
  cases j with
  | reg μ J r H ε => exact SignatureRestriction.effReg h I p.flip p.loc T hE hI hW hL J r H (bd ε) hj.2
  | lab μ J r H => exact SignatureRestriction.effLab h I p.flip p.loc T hE hI hW hL J r H hj.2
  | eqReg | eqLab => exact True.intro

include bd in
/-- The full image judgment follows from source semantics alone.
Neither derivability transport nor enabled-rule premises on the target are needed. -/
theorem sem {j : CJudg (p.thread T) E} (hj : j.Sem ((srcT).pick (srcR)) srcEff) :
    ((a).image u j).Sem ((dstT).pick (dstR)) dstEff := by
  cases j with
  | reg | lab => exact valid p T hE hI hW hL u bd hj
  | eqReg b J r v H =>
    cases b with
    | false => exact (innerReg_iff h I p.flip p.loc T hE hI hW J r v H).mpr hj
    | true => exact (eqRegR_iff h I p.flip p.loc T hE hI hW hL J r v H).mpr hj
  | eqLab b J r v H =>
    cases b with
    | false => exact (innerLab_iff h I p.flip p.loc T hE hI hW J r v H).mpr hj
    | true => exact (eqLabR_iff h I p.flip p.loc T hE hI hW hL J r v H).mpr hj

/-- Transfer the revised outer table directly, even on blocking machines.
The grade map preserves the laws' predicate tests and introduces no new
semantic promises. Axiom inclusion is only required in the forward direction. -/
theorem outerSat_of_grades (m : SignatureTransport.Grades p T E G)
    (hf : ∀ {Γ : Ctx s} (ε : E.E Γ), (E.fx ε).le (G.fx (m.grade ε)))
    (inc : ∀ {Γ ξ l} {J : LTyR (p.thread T).parts Γ l} {r v : CTm (p.thread T) Γ ξ l .reg}
      {H : CAssn (p.thread T) Γ}, Ax J r v H → p.axioms T Ay J r v H)
    (hs : (dstR).SatRun dstEff G Ay true) : (srcR).SatRun srcEff E Ax true := by
  intro Γ ξ l J r v H law hr hv
  apply (eqRegR_iff h I p.flip p.loc T hE hI hW hL J r v H).mp
  exact hs (m.lawRun inc law (fun _ hj => valid p T hE hI hW hL m.grade hf hj))
    ((validReg_iff h I p.flip p.loc T J r H).mpr hr)
    ((validReg_iff h I p.flip p.loc T J v H).mpr hv)

/-- Strict restriction inherits target satisfaction with no (I0)
premise and no choice of ghost sorts or operation contracts. -/
theorem strict_outerSat (hs : (dstR).SatRun dstEff G Ay true) :
    (srcR).SatRun srcEff (p.effects T G) (p.axioms T Ay) true := by
  intro Γ ξ l J r v H law hr hv
  exact outerSat_of_grades p T hE hI hW hL (p.grades T G) (fun _ => Fx.le_refl _)
    (fun h => h) hs law hr hv

/-- Transfer the semantic condition on the outer determinacy rule, without
enabling that rule, assuming (I0), or requiring an effect algebra. -/
theorem detSound (hd : (dstR).DetSound dstEff) : (srcR).DetSound srcEff := by
  intro Γ ξ l J H r v δ δ' hr er nr hv ev dv nv eq
  exact (eqRegR_iff h I p.flip p.loc T hE hI hW hL J r v H).mp
    (hd ((validReg_iff h I p.flip p.loc T J r H).mpr hr)
      (SignatureRestriction.effReg h I p.flip p.loc T hE hI hW hL J r H (Fx.le_refl _) er) nr
      ((validRegT_iff h I p.flip p.loc T J v H).mpr hv)
      (SignatureRestriction.effReg h I p.flip p.loc T hE hI hW hL J v H (Fx.le_refl _) ev) dv nv
      ((Revised.refinement_iff p T hE hI hW hL J r v H).mpr eq))

/-- With a target satisfying the revised table, the only additional test
for the historical table in the strict reduct is on swaps in the reduct. -/
theorem historical_iff_swaps (hs : (dstR).SatRun dstEff G Ay true) :
    (srcR).Sat srcEff (p.effects T G) (p.axioms T Ay) true ↔ PoolSwitch.ValidSwaps src := by
  rw [RunOrder.Ref.historical_sat_poolR_iff]
  exact and_iff_right (strict_outerSat p T hE hI hW hL hs)

/-- Any target that actually satisfies the historical table on runs
passes the swap test on the image too. -/
theorem strict_historical (hs : (dstR).Sat dstEff G Ay true) :
    (srcR).Sat srcEff (p.effects T G) (p.axioms T Ay) true := by
  obtain ⟨rev, sw⟩ := (RunOrder.Ref.historical_sat_poolR_iff hE hI hW hL).mp hs
  refine (historical_iff_swaps p T hE hI hW hL rev).mpr ?_
  intro Γ ξ l J H v w r hv hw
  apply (poolEqAtR_iff h I p.flip p.loc T _ _ H).mp
  exact sw _ _ ((a).term r)
    ((validReg_iff h I p.flip p.loc T J _ H).mpr hv)
    ((validReg_iff h I p.flip p.loc T J _ H).mpr hw)

end SSA.SignatureRestriction.Revised.Proofs
