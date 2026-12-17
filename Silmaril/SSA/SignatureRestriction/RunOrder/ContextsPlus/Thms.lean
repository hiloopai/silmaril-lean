module

public import Silmaril.SSA.SignatureRestriction.RunOrder.Contexts.Thms
public import Silmaril.SSA.SignatureRestriction.RunOrder.Laws.Thms
public import Silmaril.SSA.Refinement.ClosedOverPlus.Context.Thms

import Silmaril.Proofs.SSA.SignatureRestriction.RunOrder.ContextsPlus

/-! Adequacy for deadlock-sensitive release–acquire contexts in both languages. -/

public section

namespace SSA.SignatureRestriction.Revised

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
        (regFill ((a).term r)) (regFill ((a).term u)) :=
  Proofs.ra_contexts_le_plus p T R nb hr hu hl

/-- Mutual run order gives equality including possible deadlock. The target may
test the images with instructions that have no source preimage. -/
theorem ra_contexts_eq_plus (hr : CValidReg J r H) (hu : CValidReg J u H) (he : PoolEqAtR r u H) :
    ClosedOverPlus.CtxEq R₀ (p.thread T).sem (regTy J H) ∅ (regFill r) (regFill u) ∧
      ClosedOverPlus.CtxEq R T.sem (regTy ((a).label J) ((a).assn H)) ∅
        (regFill ((a).term r)) (regFill ((a).term u)) :=
  Proofs.ra_contexts_eq_plus p T R nb hr hu he

end SSA.SignatureRestriction.Revised
