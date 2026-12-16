module

public import Silmaril.SSA.SignatureRestriction.Syntax.Defs
import Silmaril.Proofs.SSA.SignatureRestriction.Syntax

/-! Computational environments and ghost annotations along the signature map. -/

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

open scoped ProdAlg

local notation "env" => envEq (𝔸 := 𝔸) h I.base
local notation "ty" => tyEq (𝔸 := 𝔸) h I.base

theorem env_inverse (γ : (I₀).env Γ) :
    (restriction h I hf hl).env Γ (elem (env Γ) γ) = γ :=
  Proofs.env_inverse h I hf hl γ

include T in
theorem value_den {A : s.Ty} (v : Tm s .pure ξ.ctx A) (γ : (I₀).env Γ) :
    I.val (SignatureTransport.value h ξ v).lg (elem (env Γ) γ) = elem (ty A) ((I₀).val v.lg γ) :=
  Proofs.value_den h I hf hl T v γ

theorem family_den {A : s.Ty} (H : Assn (I₀).toInterpretation (A :: Γ)) (γ : (I₀).env Γ) :
    ((annotations h I hf hl T).plain H).fam (elem (env Γ) γ) = family (ty A) (H.fam γ) :=
  Proofs.family_den h I hf hl T H γ

end SSA.SignatureRestriction
