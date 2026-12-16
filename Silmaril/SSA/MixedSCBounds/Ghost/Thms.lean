module

public import Silmaril.SSA.MixedSCBounds.Ghost.Defs
import Silmaril.Proofs.SSA.MixedSCBounds.Ghost

public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  (F : Type) [Nominal 𝔸 F] {I : Type} (El : I → Type) [∀ i, Nominal 𝔸 (El i)]
  (M : Machine 𝔸 (Atomic.asig 𝔸) W) (heap : W → Heap 𝔸)

theorem observing_step {g : GKind I} {a : GKind.Arg 𝔸 El (State 𝔸 F) g}
    {B : Finset 𝔸} {b : GKind.Ret 𝔸 El g} {w w' : W} :
    (observing F El M heap).ActStep ⟨.inr g, a⟩ w B b w' ↔
      B = ∅ ∧ w' = w ∧ reply El g a (heap w, emp) = some b :=
  Proofs.SSA.MixedSCBounds.observing_step F El M heap

theorem observing_equivariant (he : M.Equivariant)
    (hp : ∀ (π : FinPerm 𝔸) w, heap (π • w) = π • heap w) :
    (observing F El M heap).Equivariant :=
  Proofs.SSA.MixedSCBounds.observing_equivariant F El M heap he hp

theorem sc_not_blocked (a : (signature 𝔸 F El).Act) (z : Heap 𝔸) :
    (sc 𝔸 F El).step a z ≠ some ∅ :=
  Proofs.SSA.MixedSCBounds.sc_not_blocked F El a z

theorem sc_equivariant : (sc 𝔸 F El).Equivariant :=
  observing_equivariant F El (strong 𝔸) id strong_equivariant (fun _ _ => rfl)

/-- No observable-family premise is needed to compare the two
physical pools. They make precisely the same test. -/
theorem sc_below : Below (sc 𝔸 F El) (pool 𝔸 F El) :=
  Proofs.SSA.MixedSCBounds.sc_below F El

end Silmaril.SSA.MixedSCBounds
