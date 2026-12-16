module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Local.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqLaw.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Mach.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Local.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- Every action of the denotation is an action of the model that does not consult the frame. -/
@[reducible]
def CSemLocal (T : ThrModel I.toInterpretation 𝒩) (l : S.LTy) : (P : S.CTy) → CSem T l P → Prop
  | .lab _, f => ∀ e, Machine.Acts (I.Mt.LocalNode T.Fml) (f e)
  | .reg, c => Machine.Acts (I.Mt.LocalNode T.Fml) c

/-- An action of the model is one that does not consult the frame, in the machine of threads. -/
theorem localNode_model (hL : ∀ a, I.mach.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W) (a : I.sig.Act) :
    I.Mt.LocalNode T.Fml (⟨.inl a.kind, a.arg⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) :=
  ⟨a.kind, a.arg, rfl, Model.mt_localAct hL hW1 ⟨a.kind, a.arg⟩⟩

end Ref

end SSA.Designated
