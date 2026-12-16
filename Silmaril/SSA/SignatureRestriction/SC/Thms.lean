module

public import Silmaril.SSA.SignatureRestriction.Den.Thms
public import Silmaril.SSA.SignatureRestriction.Safety.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LePool.Thms
import Silmaril.Proofs.SSA.SignatureRestriction.SC

/-! X4 at Neel Krishnaswami’s typed SC assertions. -/

public section

namespace SSA.SignatureRestriction

open Nom Designated.Ref
open SSA.Ref (TyDen EnvDen rebase)

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  (h : Sig.Hom s t) (I : Designated.Ref.Model 𝔸 C W)
  (hf : h.eop B.flip.op = C.flip.op) (hl : h.base B.loc = C.loc)

variable (T : ThrModel I.toInterpretation (h.thr N))
  {Γ : Ctx s} {ξ : Comp Γ} {L : s.LTy} {P : s.CTy}

local notation "I₀" => reduct h I hf hl
local notation "T₀" => threads h I hf hl T

local notation "env" => envEq (𝔸 := 𝔸) h I.base
local notation "ty" => tyEq (𝔸 := 𝔸) h I.base
local notation "exitEq" => labEq (𝔸 := 𝔸) h I.base
open Designated.SC
open scoped ProdAlg

local notation "mapR" => term h I hf hl T
local notation "mapL" => label h I hf hl T
local notation "mapP" => pre h I hf hl T
local notation "hb" => actionReplies h I hf hl

theorem pre_sat (H : CAssn T₀ Γ) (γ : (I₀).env Γ) :
    (mapP H).sat (elem (env Γ) γ) = H.sat γ :=
  Proofs.pre_sat h I hf hl T H γ

theorem label_at (R : LTyR (T₀).parts Γ L) (γ : (I₀).env Γ) (a : (I₀).lab L) :
    (mapL R).at (elem (env Γ) γ) (elem (exitEq L) a) = R.at γ a :=
  Proofs.label_at h I hf hl T R γ a

theorem poolLeAt_iff (r u : CTm T₀ Γ ξ L .reg) (H : CAssn T₀ Γ) :
    PoolLeAt (mapR r) (mapR u) (mapP H) ↔ PoolLeAt r u H :=
  Proofs.poolLeAt_iff h I hf hl T r u H

theorem poolEqAt_iff (r u : CTm T₀ Γ ξ L .reg) (H : CAssn T₀ Γ) :
    PoolEqAt (mapR r) (mapR u) (mapP H) ↔ PoolEqAt r u H :=
  Proofs.poolEqAt_iff h I hf hl T r u H

theorem safeAt_iff (R : LTyR (T₀).parts Γ L) (γ : (I₀).env Γ) (D : Finset 𝔸)
    (c : (T₀).Tr ((I₀).lab L)) (q : LPart 𝔸 W T.Fml) (hc : Supports (↑D : Set 𝔸) c) :
    SafeAt (mapL R) (elem (env Γ) γ) D (tree hb (exitEq L) c) q ↔ SafeAt R γ D c q :=
  Proofs.safeAt_iff h I hf hl T R γ D c q hc

theorem validReg_iff (R : LTyR (T₀).parts Γ L) (r : CTm T₀ Γ ξ L .reg) (H : CAssn T₀ Γ) :
    CValidReg (mapL R) (mapR r) (mapP H) ↔ CValidReg R r H :=
  Proofs.validReg_iff h I hf hl T R r H

variable {K : s.LTy}

theorem validLab_iff (R : LTyR (T₀).parts Γ L) (r : CTm T₀ Γ ξ L (.lab K))
    (H : LTyR (T₀).parts Γ K) :
    CValidLab (mapL R) (mapR r) (mapL H) ↔ CValidLab R r H :=
  Proofs.validLab_iff h I hf hl T R r H

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

local notation "target" => EqSem.pool T hE hI hW hL
local notation "source" => EqSem.pool T₀ (equivariant h I hf hl hE)
  (noInvent h I hf hl hI) hW (localActions h I hf hl hL)

theorem eqReg_iff (R : LTyR (T₀).parts Γ L) (r u : CTm T₀ Γ ξ L .reg) (H : CAssn T₀ Γ) :
    CEqReg target (mapL R) (mapR r) (mapR u) (mapP H) ↔ CEqReg source R r u H :=
  Proofs.eqReg_iff h I hf hl T hE hI hW hL R r u H

/-- Refinement as each language's own designated choice equation. -/
theorem refinement_iff (R : LTyR (T₀).parts Γ L) (r u : CTm T₀ Γ ξ L .reg) (H : CAssn T₀ Γ) :
    CEqReg target (mapL R) (CTm.choice (mapR r) (mapR u)) (mapR u) (mapP H) ↔
      CEqReg source R (CTm.choice r u) u H :=
  Proofs.refinement_iff h I hf hl T hE hI hW hL R r u H

theorem eqLab_iff (R : LTyR (T₀).parts Γ L) (r u : CTm T₀ Γ ξ L (.lab K))
    (H : LTyR (T₀).parts Γ K) :
    CEqLab target (mapL R) (mapR r) (mapR u) (mapL H) ↔ CEqLab source R r u H :=
  Proofs.eqLab_iff h I hf hl T hE hI hW hL R r u H

end SSA.SignatureRestriction
