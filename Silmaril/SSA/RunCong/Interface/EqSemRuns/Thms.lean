module

public import Silmaril.SSA.RunCong.Interface.EqSemRuns.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqSemRuns.lean
   Revision 19b93989c0e5fa834f9d6f55e99d1fc3b8feda3f.
   See docs/ssa/ssa-v2/comparisons/run-cong-interface.md. -/

@[expose] public section
namespace SSA.Designated.SC
open Nom SepAlg SSA.Designated.Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩}

/-- The second of two equal trees is valid on runs. -/
theorem _root_.SSA.SC.EqSemRuns.safe' (E : EqSemRuns T) {X : Type} [Nominal 𝔸 X]
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' : T.Tr X}
    {p : Part 𝔸 W T.Fml} (h : E.Rel Q Sp D c c' p) : Pool.ValidRuns I.Mt T.sem Q Sp D c' p :=
  E.safe (E.symm h)

namespace EqSemRuns
export _root_.SSA.SC.EqSemRuns (mk Rel safe safe' refl symm trans bind dagger fork frame forget)
end EqSemRuns

end SSA.Designated.SC
