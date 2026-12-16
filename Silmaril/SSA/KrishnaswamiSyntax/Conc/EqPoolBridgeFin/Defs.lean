module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolBridgeFin.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqPoolLaw.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolBridgeFin.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

/-- (P7) at the postcondition of pools, for the finite runs: thread trees that are equal at a type
make pools with the same ends and the same finite traces. -/
def PoolBridgeTFin (T : ThrModel I.toInterpretation) : Prop :=
  ∀ {X : Type} [Nominal 𝔸 X] {D : Finset 𝔸} {c c' : T.Tr X} {p : Part 𝔸 W T.Fml},
    I.Mt.TEqRev T.sem (fun _ => Set.univ) (fun _ => ∅) D c c' p →
      Pool.ShowsFinS I.Mt T.sem (fun _ => ∅) D c c' p ∧
        Pool.ShowsFinS I.Mt T.sem (fun _ => ∅) D c' c p

/-- (P7) at the postcondition of pools, for the infinite runs: thread trees that are equal at a
type make pools with the same divergences and the same infinite runs. -/
def PoolBridgeTInf (T : ThrModel I.toInterpretation) : Prop :=
  ∀ {X : Type} [Nominal 𝔸 X] {D : Finset 𝔸} {c c' : T.Tr X} {p : Part 𝔸 W T.Fml},
    I.Mt.TEqRev T.sem (fun _ => Set.univ) (fun _ => ∅) D c c' p →
      Pool.ShowsInfS I.Mt T.sem (fun _ => ∅) D c c' p

end Ref

end SSA.Interpreted
