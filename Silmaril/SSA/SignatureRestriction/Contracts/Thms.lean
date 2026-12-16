module

public import Silmaril.SSA.SignatureRestriction.Contracts.Defs
import Silmaril.Proofs.SSA.SignatureRestriction.Contracts

/-! X2 for action contracts including fresh outputs and arbitrary frames. -/

public section

namespace SSA.SignatureRestriction

open Nom Designated.Ref
open SSA.Ref (TyDen EnvDen rebase)

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  (h : Sig.Hom s t) (I : Designated.Ref.Model 𝔸 C W)
  (hf : h.eop B.flip.op = C.flip.op) (hl : h.base B.loc = C.loc)

local notation "I₀" => reduct h I hf hl
local notation "hom" => h.actHom (𝔸 := 𝔸) I.base

variable {k : s.EOp}

/-- The reduct validates the whole framed specification, including existence. -/
theorem spec_valid {S : Spec (I₀).toInterpretation k} {U : Spec I.toInterpretation (h.eop k)}
    {fresh fresh' : Prop} (c : Contract h I hf hl S U) (fr : fresh → fresh') (hv : U.Valid fresh') :
    S.Valid fresh :=
  Proofs.spec_valid h I hf hl c fr hv

theorem readOnly (hr : I.ReadOnly (h.eop k)) : (I₀).ReadOnly k :=
  Proofs.readOnly h I hf hl hr

theorem deterministic (hd : I.Deterministic (h.eop k)) : (I₀).Deterministic k :=
  Proofs.deterministic h I hf hl hd

variable (T : ThrModel I.toInterpretation (h.thr N))
  {S : CEffAlg (threads h I hf hl T)} {U : CEffAlg T}

theorem actValid (hr : Reports h I hf hl T S U .ro) (hd : Reports h I hf hl T S U .det)
    (hu : U.ActValid) : S.ActValid :=
  Proofs.actValid h I hf hl T hr hd hu

end SSA.SignatureRestriction
