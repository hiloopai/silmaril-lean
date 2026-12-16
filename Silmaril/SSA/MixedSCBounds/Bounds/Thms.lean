module

public import Silmaril.SSA.MixedSCBounds.Upper.Thms
public import Silmaril.SSA.MixedSCBounds.Ghost.Thms
public import Silmaril.SSA.MixedSCBounds.Projection.Thms
import Silmaril.Proofs.SSA.MixedSCBounds.Bounds

public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X]

/-- The upper bound for the uninstrumented pool. -/
theorem atomic_projection :
    Projection (X := X) (Atomic.mach 𝔸) (flat 𝔸) logs (fun _ m => Atomic.Chain m) :=
  Proofs.SSA.MixedSCBounds.atomic_projection

variable (F : Type) [Nominal 𝔸 F] {I : Type} (El : I → Type) [∀ i, Nominal 𝔸 (El i)]

theorem pool_not_blocked (a : ((signature 𝔸 F El).withView 𝔸).Act) (m : Mem 𝔸) :
    (pool 𝔸 F El).step a m ≠ some ∅ :=
  Proofs.SSA.MixedSCBounds.pool_not_blocked F El a m

/-- S2 through all scheduler and ghost steps. The ghost reply
uses only the heap of last values. No safety premise is needed. -/
theorem mixed_projection :
    Projection (X := X) (pool 𝔸 F El) (observing F El (flat 𝔸) lastHeap) logs
      (fun _ m => Atomic.Chain m) :=
  Proofs.SSA.MixedSCBounds.mixed_projection F El

end Silmaril.SSA.MixedSCBounds
