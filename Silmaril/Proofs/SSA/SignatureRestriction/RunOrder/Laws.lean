module

public import Silmaril.SSA.SignatureRestriction.Strict.Thms
public import Silmaril.SSA.SignatureTransport.RunOrder.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Compatibility.Satisfaction.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolRLaw.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Thread.PoolLawGoalsR.Thms

/-! Satisfaction for Neel Krishnaswami's revised table with the order on runs. -/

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

/-- Nonblocking is needed only on the image, with its mapped arguments. -/
theorem not_blocked_iff :
    (∀ x w, p.model.mach.step x w ≠ some ∅) ↔
      ∀ x w, I.mach.step ((h.actHom (𝔸 := 𝔸) I.base).act x) w ≠ some ∅ := by
  exact forall_congr' fun x => forall_congr' fun w =>
    not_congr (I.mach.restrict_step_eq_some_empty (h.actHom (𝔸 := 𝔸) I.base) x w)

/-- The inner law table has the same exact axiom test as before. -/
theorem innerSat_iff :
    (srcT).SatRun srcEff E Ax false ↔
      ∀ {Γ ξ l} {J : LTyR (p.thread T).parts Γ l} {r u : CTm (p.thread T) Γ ξ l .reg}
        {H : CAssn (p.thread T) Γ}, Ax J r u H →
        CValidReg ((a).label J) ((a).term r) ((a).assn H) →
        CValidReg ((a).label J) ((a).term u) ((a).assn H) →
        TEqAt ((a).label J) ((a).term r) ((a).term u) ((a).assn H) := by
  exact RunOrder.Ref.satRun_inner_iff.trans
    (SignatureRestriction.innerSat_iff h I p.flip p.loc T hE hI hW hL Ax)

/-- For the order on runs and the revised laws, (I0) on the source
reduces satisfaction to testing only the images of user axioms. -/
theorem outerSat_iff (nb : ∀ x w, p.model.mach.step x w ≠ some ∅) :
    (srcR).SatRun srcEff E Ax true ↔
      ∀ {Γ ξ l} {J : LTyR (p.thread T).parts Γ l} {r u : CTm (p.thread T) Γ ξ l .reg}
        {H : CAssn (p.thread T) Γ}, Ax J r u H →
        CValidReg ((a).label J) ((a).term r) ((a).assn H) →
        CValidReg ((a).label J) ((a).term u) ((a).assn H) →
        PoolEqAtR ((a).term r) ((a).term u) ((a).assn H) := by
  constructor
  · intro hs Γ ξ l J r u H ha hr hu
    have eq := (RunOrder.Ref.sat_poolR_iff e₀ i₀ hW l₀).mp hs (.ax ha)
      ((validReg_iff h I p.flip p.loc T J r H).mp hr)
      ((validReg_iff h I p.flip p.loc T J u H).mp hu)
    exact (poolEqAtR_iff h I p.flip p.loc T r u H).mpr eq
  · intro he
    refine RunOrder.Ref.sat_ofPoolR e₀ i₀ hW nb l₀ ?_
      (poolThreadLawsR e₀ i₀ hW l₀ nb srcEff E)
    intro Γ ξ l J r u H ha hr hu
    exact (poolEqAtR_iff h I p.flip p.loc T r u H).mp (he ha
      ((validReg_iff h I p.flip p.loc T J r H).mpr hr)
      ((validReg_iff h I p.flip p.loc T J u H).mpr hu))

/-- Pull back outer satisfaction. The source effects need not be a restriction.
Only the image of each source axiom must be a target axiom. -/
theorem outerSat (nb : ∀ x w, p.model.mach.step x w ≠ some ∅)
    (inc : ∀ {Γ ξ l} {J : LTyR (p.thread T).parts Γ l} {r u : CTm (p.thread T) Γ ξ l .reg}
      {H : CAssn (p.thread T) Γ}, Ax J r u H → p.axioms T Ay J r u H)
    (hs : (dstR).SatRun dstEff G Ay true) : (srcR).SatRun srcEff E Ax true := by
  apply (outerSat_iff p T hE hI hW hL nb).mpr
  intro Γ ξ l J r u H ha hr hu
  exact (RunOrder.Ref.sat_poolR_iff hE hI hW hL).mp hs (.ax (inc ha)) hr hu

variable {Γ : Ctx s} {ξ : Comp Γ} {l : s.LTy} (J : LTyR (p.thread T).parts Γ l)
  (r u : CTm (p.thread T) Γ ξ l .reg) (H : CAssn (p.thread T) Γ)

/-- Choice commutes with the map. Comparing the two equations needs no (I0). -/
theorem refinement_iff :
    CEqReg dstR ((a).label J) (CTm.choice ((a).term r) ((a).term u)) ((a).term u) ((a).assn H) ↔
      CEqReg srcR J (CTm.choice r u) u H := by
  rw [← p.choice T r u]
  exact eqRegR_iff h I p.flip p.loc T hE hI hW hL J (CTm.choice r u) u H

/-- On the image this identifies target refinement with the five source tests.
Target actions outside the image may block. -/
theorem refinement_test (nb : ∀ x w, p.model.mach.step x w ≠ some ∅) :
    CEqReg dstR ((a).label J) (CTm.choice ((a).term r) ((a).term u)) ((a).term u) ((a).assn H) ↔
      CValidReg J r H ∧ CValidReg J u H ∧ PoolLeAtR r u H := by
  exact (refinement_iff p T hE hI hW hL J r u H).trans (ceqReg_poolR_le_iff e₀ i₀ hW nb l₀)

end SSA.SignatureRestriction.Revised.Proofs
