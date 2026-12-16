module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolBridgeFin.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolBridgeTEq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolBridgeFin.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- (P7) at the postcondition of pools, for the finite runs: thread trees that are equal at a type
make pools with the same ends and the same finite traces. -/
def PoolBridgeTFinD16 (T : ThrModelD16 I) : Prop :=
  ∀ {X : Type} [Nominal 𝔸 X] {D : Finset 𝔸} {c c' : T.Tr X} {p : Part 𝔸 W T.Fml},
    I.Mt.TEqRev T.sem (fun _ => Set.univ) (fun _ => ∅) D c c' p →
      Pool.ShowsFinS I.Mt T.sem (fun _ => ∅) D c c' p ∧
        Pool.ShowsFinS I.Mt T.sem (fun _ => ∅) D c' c p

/-- (P7) at the postcondition of pools, for the infinite runs: thread trees that are equal at a
type make pools with the same divergences and the same infinite runs. -/
def PoolBridgeTInfD16 (T : ThrModelD16 I) : Prop :=
  ∀ {X : Type} [Nominal 𝔸 X] {D : Finset 𝔸} {c c' : T.Tr X} {p : Part 𝔸 W T.Fml},
    I.Mt.TEqRev T.sem (fun _ => Set.univ) (fun _ => ∅) D c c' p →
      Pool.ShowsInfS I.Mt T.sem (fun _ => ∅) D c c' p

end Ref

end SSA
