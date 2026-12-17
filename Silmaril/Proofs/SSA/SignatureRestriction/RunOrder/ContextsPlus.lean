module

public import Silmaril.SSA.SignatureRestriction.RunOrder.Contexts.Thms
public import Silmaril.SSA.SignatureRestriction.RunOrder.Laws.Thms
public import Silmaril.SSA.Refinement.ClosedOverPlus.Context.Thms

/-! Adequacy for deadlock-sensitive release–acquire contexts in both languages. -/

public section

namespace SSA.SignatureRestriction.Revised.Proofs

open Nom Designated.Ref Designated.SC Refinement
open scoped ProdAlg

variable {𝔸 W Mem : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 Mem]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  {h : Sig.Hom s t} {I : Designated.Ref.Model 𝔸 C W}
  (p : SignatureTransport.Restriction h I B) (T : ThrModel I.toInterpretation (h.thr N))
  (R : RAV.Over I.Mt Mem) (nb : ∀ x w, I.mach.step x w ≠ some ∅)
  {Γ : Ctx s} {ξ : Comp Γ} {l : s.LTy} {J : LTyR (p.thread T).parts Γ l}
  {r u : CTm (p.thread T) Γ ξ l .reg} {H : CAssn (p.thread T) Γ}

local notation "R₀" => Viewed.restricted p R
local notation "a" => p.annotations T

include nb

/-- Run refinement on valid source regions gives inclusion of erased RA observations
in all permitted source and target contexts. I0 is imposed on all target actions. -/
theorem ra_contexts_le_plus (hr : CValidReg J r H) (hu : CValidReg J u H) (hl : PoolLeAtR r u H) :
    ClosedOverPlus.CtxLe R₀ (p.thread T).sem (regTy J H) ∅ (regFill r) (regFill u) ∧
      ClosedOverPlus.CtxLe R T.sem (regTy ((a).label J) ((a).assn H)) ∅
        (regFill ((a).term r)) (regFill ((a).term u)) := by
  have nb₀ := (not_blocked_iff p).mpr (fun _ w => nb _ w)
  have vr := (validReg_iff h I p.flip p.loc T J r H).mpr hr
  have vu := (validReg_iff h I p.flip p.loc T J u H).mpr hu
  have le := (poolLeAtR_iff h I p.flip p.loc T r u H).mpr hl
  constructor
  · apply ClosedOverPlus.ctxLe R₀ (Model.mt_not_blocked nb₀) (p.thread T).sem_smul hr.has hu.has
    intro k γo D q _ hγ hq hm
    exact hl.leR hr hu γo.1 (q, γo.2) hm D (supp_env_subset hγ) hq
  · apply ClosedOverPlus.ctxLe R (Model.mt_not_blocked nb) T.sem_smul vr.has vu.has
    intro k γo D q _ hγ hq hm
    exact le.leR vr vu γo.1 (q, γo.2) hm D (supp_env_subset hγ) hq

/-- Mutual run order gives equality including possible deadlock. The target may
test the images with instructions that have no source preimage. -/
theorem ra_contexts_eq_plus (hr : CValidReg J r H) (hu : CValidReg J u H) (he : PoolEqAtR r u H) :
    ClosedOverPlus.CtxEq R₀ (p.thread T).sem (regTy J H) ∅ (regFill r) (regFill u) ∧
      ClosedOverPlus.CtxEq R T.sem (regTy ((a).label J) ((a).assn H)) ∅
        (regFill ((a).term r)) (regFill ((a).term u)) := by
  have nb₀ := (not_blocked_iff p).mpr (fun _ w => nb _ w)
  have vr := (validReg_iff h I p.flip p.loc T J r H).mpr hr
  have vu := (validReg_iff h I p.flip p.loc T J u H).mpr hu
  have eq := (poolEqAtR_iff h I p.flip p.loc T r u H).mpr he
  exact ⟨ClosedOverPlus.ctxEq R₀ (Model.mt_not_blocked nb₀) (p.thread T).sem_smul hr.has hu.has
    (he.equivR hr hu), ClosedOverPlus.ctxEq R (Model.mt_not_blocked nb) T.sem_smul vr.has vu.has
    (eq.equivR vr vu)⟩

end SSA.SignatureRestriction.Revised.Proofs
