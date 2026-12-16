module

public import Silmaril.SSA.MixedSCBounds.Examples.Defs
import Silmaril.Proofs.SSA.MixedSCBounds.Examples

public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV Silmaril.SSA.MixedSafety
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] (l : 𝔸)

/-- Generate the common memory by two successful machine actions. -/
theorem make_pair :
    (Atomic.mach 𝔸).ActStep ⟨.inr .allocAt, (.num 0, RA.View.zero)⟩ FMap.empty {l}
      (l, initialView l) (allocated l) ∧
    CASOutcomes.Step l (.num 0) (.num 1) (initialView l) (allocated l) (.inr .unit) (writer l) (updated l) ∧
    Atomic.Chain (updated l) :=
  Proofs.SSA.MixedSCBounds.make_pair l

variable (F : Type) [Nominal 𝔸 F] {I : Type} (El : I → Type) [∀ i, Nominal 𝔸 (El i)]

/-- A fault-free observer at the older view can exit returning
0 on failure. The strong pool cannot return any failure. -/
theorem strict_lower :
    ¬ RPoolFaults (pool 𝔸 F El) (testCAS l F El, Views.init (initialView l)) (updated l) ∧
    RPoolExitsV (pool 𝔸 F El) (testCAS l F El, Views.init (initialView l)) (updated l)
      ∅ (.inl (.num 0)) (initialView l) (updated l) ∧
    ∀ B v w, ¬ (sc 𝔸 F El).PoolExits (testCAS l F El) (erase (updated l)) B (.inl v) w :=
  Proofs.SSA.MixedSCBounds.strict_lower l F El

/-- At the writer's view the RA pool is fault-free and can
succeed, but never fail. SC♭ still admits the old failure. -/
theorem strict_upper :
    ¬ RPoolFaults (pool 𝔸 F El) (testCAS l F El, Views.init (writer l)) (updated l) ∧
    (∃ U n, RPoolExitsV (pool 𝔸 F El) (testCAS l F El, Views.init (writer l)) (updated l)
      ∅ (.inr .unit) U n) ∧
    (∀ B v n, ¬ RPoolExits (pool 𝔸 F El) (testCAS l F El, Views.init (writer l)) (updated l) B (.inl v) n) ∧
    (observing F El (flat 𝔸) lastHeap).PoolExits (testCAS l F El) (logs (updated l))
      ∅ (.inl (.num 0)) (logs (updated l)) :=
  Proofs.SSA.MixedSCBounds.strict_upper l F El

/-- The same view that can issue CAS has not seen the last
write for ordinary read. Neither comparison pool detects this
race fault. This is a physical pool, without an ownership premise. -/
theorem hidden_race :
    RPoolFaults (pool 𝔸 F El) (testRead l F El, Views.init (initialView l)) (updated l) ∧
    ¬ (sc 𝔸 F El).PoolFaults (testRead l F El) (erase (updated l)) ∧
    ¬ (observing F El (flat 𝔸) lastHeap).PoolFaults (testRead l F El) (logs (updated l)) :=
  Proofs.SSA.MixedSCBounds.hidden_race l F El

/-- The writer's current view rules out stale
mismatches on every run of this test. -/
theorem writer_matches : Matches (testCAS l F El, Views.init (writer l)) (updated l) :=
  Proofs.SSA.MixedSCBounds.writer_matches l F El

end Silmaril.SSA.MixedSCBounds
