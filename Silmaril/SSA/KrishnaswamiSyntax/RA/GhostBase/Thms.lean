module

public import Silmaril.SSA.KrishnaswamiDec16.RA.GhostBase.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.Mach.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Std.Model.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/GhostBase.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)

include R

/-- The machine of a model is equivariant, if there is an RA machine over its machine of
threads. -/
theorem mach_equivariant_of_over : I.mach.Equivariant :=
  Machine.equivariant_of_withGhostT R.sc_equivariant

/-- The machine of a model does not invent names, if there is an RA machine over its machine of
threads. -/
theorem mach_noInvent_of_over : I.mach.NoInvent :=
  Machine.noInvent_of_withGhostT R.sc_noInvent

/-- No action of the machine of a model consults the frame, if there is an RA machine over its
machine of threads. -/
theorem mach_localAct_of_over (a : (actSigOf S I.base).Act) : I.mach.LocalAct a :=
  Machine.localAct_of_withGhostT (El := TyDen I.base) (R.sc_localAct ⟨.inl a.kind, a.arg⟩)

end Ref

end SSA.Interpreted
