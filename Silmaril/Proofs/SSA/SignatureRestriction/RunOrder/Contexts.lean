module

public import Silmaril.SSA.SignatureRestriction.RA.Typed.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Conc.EqPoolHolesR.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.PoolAdequacy.Thms

/-! Transfer a run equation to Neel Krishnaswami's RA contexts in both languages. -/

public section

namespace SSA.SignatureRestriction.Revised.Proofs

open Nom Designated.Ref Designated.SC
open scoped ProdAlg

variable {𝔸 W Mem : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 Mem]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  {h : Sig.Hom s t} {I : Designated.Ref.Model 𝔸 C W}
  (p : SignatureTransport.Restriction h I B) (T : ThrModel I.toInterpretation (h.thr N))
  [Nonempty T.Fml] (R : RAV.Over I.Mt Mem)
  {Γ : Ctx s} {ξ : Comp Γ} {l : s.LTy} {J : LTyR (p.thread T).parts Γ l}
  {r u : CTm (p.thread T) Γ ξ l .reg} {H : CAssn (p.thread T) Γ}

local notation "R₀" => Viewed.restricted p R
local notation "a" => p.annotations T

/-- Equality of valid regions in the restricted SC run order implies ordinary
RA contextual equality over *both* signatures, including new target contexts.
This uses the overlay. There is no nonblocking or derivability premise. -/
theorem ra_contexts (hr : CValidReg J r H) (hu : CValidReg J u H) (he : PoolEqAtR r u H) :
    (R₀).CtxEq (p.thread T).sem (regTy J H) ∅ (regFill r) (regFill u) ∧
      R.CtxEq T.sem (regTy ((a).label J) ((a).assn H)) ∅
        (regFill ((a).term r)) (regFill ((a).term u)) := by
  let : Nonempty (p.thread T).Fml := ‹Nonempty T.Fml›
  constructor
  · exact RAV.Over.ctxEq_iff.mpr (PoolEqAt.ctxEq (mach_equivariant_of_over R₀)
      (mach_noInvent_of_over R₀) (R₀).sc_w1 (mach_localAct_of_over R₀) hr hu he.poolEqAt)
  · exact RAV.Over.ctxEq_iff.mpr (PoolEqAt.ctxEq (mach_equivariant_of_over R)
      (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R)
      ((validReg_iff h I p.flip p.loc T J r H).mpr hr)
      ((validReg_iff h I p.flip p.loc T J u H).mpr hu)
      ((poolEqAt_iff h I p.flip p.loc T r u H).mpr he.poolEqAt))

end SSA.SignatureRestriction.Revised.Proofs
