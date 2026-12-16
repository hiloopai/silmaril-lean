module

public import Silmaril.SSA.SignatureRestriction.Model.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.TermNode.Thms

/-! Changing signatures of Krishnaswami’s annotated regions and label terms. -/

@[expose] public section

namespace SSA.SignatureRestriction

open Nom Designated.Ref
open scoped ProdAlg
open SSA.Ref (TyDen EnvDen rebase)

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  (h : Sig.Hom s t) (I : Designated.Ref.Model 𝔸 C W)
  (hf : h.eop B.flip.op = C.flip.op) (hl : h.base B.loc = C.loc)

variable (T : ThrModel I.toInterpretation (h.thr N))
  {Γ : Ctx s} {ξ : Comp Γ} {L : s.LTy} {P : s.CTy}

local notation "I₀" => reduct h I hf hl
local notation "T₀" => threads h I hf hl T

/-- Use exactly the annotation and term map used for derivations (X1). -/
abbrev annotations := (restriction h I hf hl).annotations T

abbrev pre (H : CAssn T₀ Γ) := (annotations h I hf hl T).assn H

noncomputable abbrev term (r : CTm T₀ Γ ξ L P) := (annotations h I hf hl T).term r

abbrev label (R : LTyR (T₀).parts Γ L) := (annotations h I hf hl T).label R

end SSA.SignatureRestriction
