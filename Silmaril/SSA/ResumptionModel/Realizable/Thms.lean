module

public import Silmaril.SSA.ResumptionModel.Machine.Thms
public import Silmaril.SSA.ResumptionModel.Obstruction.Thms
import Silmaril.Proofs.SSA.ResumptionModel.Realizable

public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 P L Y : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 P] [Nominal 𝔸 L] [Nominal 𝔸 Y]

/-- The wait-fixed carrier permits a segment with the infinite bit set
at every position even if marked moves are impossible. -/
theorem infinite_segment (E : Seg.NEnv 𝔸 P L) :
    ∃ s : (Seg.segN 𝔸 E).T Y, Invariant E s ∧ ∀ p, (s.1.1 p).ex = ∅ ∧ (s.1.1 p).inf :=
  Proofs.infinite_segment E

variable {Fml X W : Type u} [Nominal 𝔸 Fml] [Nominal 𝔸 X] [NomSepAlg 𝔸 W]
  {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)

/-- With no marked move, even a zero-exit, invariant, wait-fixed segment
may be outside the image of every class at this fitting position. -/
theorem unrealizable (i : Test 𝔸 W) (hm : ∀ q N q', ¬ i.env.move q N true q') :
    ∃ s : (Seg.segN 𝔸 (i.env.nenv i.named)).T (Head 𝔸 Fml X (Classes hE hI hW Fml X)),
      Invariant (i.env.nenv i.named) s ∧ (∀ p, (s.1.1 p).ex = ∅) ∧
        ∀ q, out hE hI hW q i ≠ s.1.1 i.pos :=
  Proofs.unrealizable hE hI hW i hm

end Silmaril.SSA.ResumptionModel
