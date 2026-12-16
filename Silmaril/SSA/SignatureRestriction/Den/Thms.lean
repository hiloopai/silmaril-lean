module

public import Silmaril.SSA.SignatureRestriction.Den.Defs
import Silmaril.Proofs.SSA.SignatureRestriction.Den

/-! X0 for all annotated constructors of Neel Krishnaswami’s calculus. -/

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

/-- X0 on the entire annotated syntax, including recursive labels. -/
theorem den (r : CTm T₀ Γ ξ L P) (γ : (I₀).env Γ) :
    DenEq h I hf hl T L P (r.den γ) ((term h I hf hl T r).den (elem (env Γ) γ)) :=
  Proofs.den h I hf hl T r γ

end SSA.SignatureRestriction
