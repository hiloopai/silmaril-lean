module

public import Silmaril.SSA.SignatureRestriction.Carriers.Thms
public import Silmaril.SSA.SignatureTransport.Model.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Mach.Thms

/-! Restrict a designated model, including its observation guard and thread structure. -/

@[expose] public section

namespace SSA.SignatureRestriction

open Nom Designated.Ref
open SSA.Ref (TyDen EnvDen rebase)

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  (h : Sig.Hom s t) (I : Designated.Ref.Model 𝔸 C W)
  (hf : h.eop B.flip.op = C.flip.op) (hl : h.base B.loc = C.loc)

/-- Package the designation equalities for the common X0–X4 translation. -/
abbrev restriction : SignatureTransport.Restriction h I B := ⟨hf, hl⟩

/-- Reuse the X1 reduct, including the observation policy. -/
abbrev reduct := (restriction h I hf hl).model

local notation "I₀" => reduct h I hf hl

/-- Both name interpretations, formulas, levels and their meanings on parts are shared. -/
abbrev threads (T : ThrModel I.toInterpretation (h.thr N)) := (restriction h I hf hl).thread T

theorem equivariant (hE : I.mach.Equivariant) : (I₀).mach.Equivariant :=
  I.restrict_equivariant h B hf hl hE

theorem noInvent (hI : I.mach.NoInvent) : (I₀).mach.NoInvent :=
  I.restrict_noInvent h B hf hl hI

theorem localActions (hL : ∀ a, I.mach.LocalAct a) : ∀ a, (I₀).mach.LocalAct a :=
  fun _ => localAct (replies h I.base) (hL _)

/-- The action map of the typed tree, including families and fresh names. -/
def actions : ActSig.Hom 𝔸 (I₀).sig I.sig where
  kind
    | .inl k => .inl (h.eop k)
    | .inr (.inhale A) => .inr (.inhale (h.ty A))
    | .inr (.exhale A) => .inr (.exhale (h.ty A))
    | .inr (.observe A) => .inr (.observe (h.ty A))
    | .inr .new => .inr .new
  arg
    | .inl k => (h.actHom I.base).arg k
    | .inr (.inhale A) | .inr (.exhale A) | .inr (.observe A) => family (tyEq h I.base A)
    | .inr .new => id
  ret
    | .inl k => (h.actHom I.base).ret k
    | .inr (.inhale A) | .inr (.exhale A) | .inr (.observe A) => elem (tyEq h I.base A).symm
    | .inr .new => id
  arg_smul π
    | .inl k => (h.actHom I.base).arg_smul π k
    | .inr (.inhale A) | .inr (.exhale A) | .inr (.observe A) => family_smul (tyEq h I.base A) π
    | .inr .new => fun _ => rfl
  ret_smul π
    | .inl k => (h.actHom I.base).ret_smul π k
    | .inr (.inhale A) | .inr (.exhale A) | .inr (.observe A) => elem_smul (tyEq h I.base A).symm π
    | .inr .new => fun _ => rfl

end SSA.SignatureRestriction
