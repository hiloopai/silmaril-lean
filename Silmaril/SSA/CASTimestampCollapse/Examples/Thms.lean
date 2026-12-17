module

public import Silmaril.SSA.CASTimestampCollapse.Examples.Defs
import Silmaril.Proofs.SSA.CASTimestampCollapse.Examples

/-! A physical interference test on Neel Krishnaswami's scheduler. -/

public section
namespace SSA.CASTimestampCollapse.Examples

open Nom RAV CASViewRefinement

/-- At a genuinely reachable input the ignored CAS succeeds and the child
can finish. Putting the same CAS inside the fork permits a fault. -/
theorem fork_timing :
    ∃ l : ℕ,
      let V := RA.View.pt l 1
      let W := RA.View.pt l 2
      let m := initial l
      let n := m.insert l ⟨CASDiscard.history l (.num 0) (.num 0)⟩
      (∀ body ∈ [direct, early, late], RPoolStep (Atomic.mach ℕ)
        (start (allocate body) RA.View.zero) FMap.empty {l} (start (body l) V) m) ∧
      Clocked (Views.init V) m ∧ CASOutcomes.Step l (.num 0) (.num 0) V m (.inr .unit) W n ∧
      ErasedLe (start (early l) V) m (start (direct l) V) m ∧
      (∃ B, RPoolExitsV (Atomic.mach ℕ) (start (early l) V) m B () W n) ∧
      RPoolFaults (Atomic.mach ℕ) (start (late l) V) m :=
  Proofs.Tests.fork_timing

/-- Starting from empty memory, inserting the CAS in the parent of an
existing ordinary reader can fault. This is a physical test with no typing
claim about mixed access to the cell. -/
theorem interference :
    let c := start (allocate late) RA.View.zero
    let d := start (allocate direct) RA.View.zero
    RPoolFaults (Atomic.mach ℕ) c FMap.empty ∧ ¬ RPoolFaults (Atomic.mach ℕ) d FMap.empty ∧
      ¬ Pool.OutLe (observed c FMap.empty) (observed d FMap.empty) :=
  Proofs.Tests.interference

end SSA.CASTimestampCollapse.Examples
