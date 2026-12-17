module

public import Silmaril.SSA.SignatureRestriction.Specification.Thms
public import Silmaril.SSA.SignatureTransport.Strict.Defs

/-! Soundness of Neel Krishnaswami's guarded calculus under strict X1 restriction. -/

@[expose] public section

namespace SSA.SignatureRestriction

open Nom Designated.Ref
open SignatureTransport (Restriction)

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  {h : Sig.Hom s t} {I : Designated.Ref.Model 𝔸 C W}
  (p : Restriction h I B) (T : ThrModel I.toInterpretation (h.thr N))
  {Sg : Specs I.toInterpretation} (g : Restriction.GhostSort (h := h) T Sg.lift)

/-- Underlying SC contracts. Lifting ignores the sequential axiom slot.
The concurrent calculus uses the region axioms of `p.axioms`. -/
def strictSpecs : Specs p.model.toInterpretation where
  sp k := specification h I p.flip p.loc (Sg.sp (h.eop k)) (g.sort k) (g.eqn k).symm
  fresh k := Sg.fresh (h.eop k)
  ax := fun _ _ _ _ => False

end SSA.SignatureRestriction
