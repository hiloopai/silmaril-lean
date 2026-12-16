module

public import Silmaril.SSA.SignatureRestriction.Model.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffGen.Thms

/-! Compatibility of operation specifications and action predicates. -/

@[expose] public section

namespace SSA.SignatureRestriction

open Nom Designated.Ref
open SSA.Ref (TyDen EnvDen rebase)

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  (h : Sig.Hom s t) (I : Designated.Ref.Model 𝔸 C W)
  (hf : h.eop B.flip.op = C.flip.op) (hl : h.base B.loc = C.loc)

local notation "I₀" => reduct h I hf hl
local notation "A" => h.actHom (𝔸 := 𝔸) I.base

/-- The ghost witness can depend on the owned input. Equality of the *unions* of
names suffices both for freshness and for the upper bound on names returned. -/
def Contract {k : s.EOp} (S : Spec (I₀).toInterpretation k)
    (U : Spec I.toInterpretation (h.eop k)) : Prop :=
  ∀ a b w, w ∈ S.pre a b → ∃ b', w ∈ U.pre ((A).arg k a) b' ∧
    supp ((A).arg k a) ∪ supp b' ∪ supp w = supp (𝔸 := 𝔸) a ∪ supp b ∪ supp w ∧
    ∀ x, U.post ((A).arg k a) b' x ⊆ S.post a b ((A).ret k x)

variable (T : ThrModel I.toInterpretation (h.thr N))

/-- A predicate promised about an opcode must be promised at some target call
of the image opcode. The model predicates are global per opcode. -/
def Reports (S : CEffAlg (threads h I hf hl T)) (U : CEffAlg T) (π : Pred) : Prop :=
  ∀ {Γ : Ctx s} k (v : Tm s .pure Γ (s.esrc k)), S.pred π (S.act k v) →
    ∃ (Δ : Ctx t) (v' : Tm t .pure Δ (t.esrc (h.eop k))), U.pred π (U.act (h.eop k) v')

end SSA.SignatureRestriction
