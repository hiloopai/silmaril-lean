module

public import Silmaril.SSA.CASTimestampCollapse.Defs
import Silmaril.Proofs.SSA.CASTimestampCollapse.Views

/-! One-way discard on Neel Krishnaswami's physical atomic RA scheduler. -/

public section
namespace SSA.CASTimestampCollapse

open Nom RAV CASViewRefinement
variable {A : Type} [DecidableEq A] {l : A} {k : ℕ} {m n : Mem A}

/-- Removing the repeated timestamp preserves every live cell's last value. -/
theorem Memory.same_heap (p : Memory l k m n) : erase m = erase n :=
  Proofs.same_heap p

variable [Infinite A]

/-- Fresh choices of the upper run are available below even when the
histories have different lengths. -/
theorem Memory.support (p : Memory l k m n) : supp (𝔸 := A) m ⊆ supp n :=
  Proofs.memory_supp p

end SSA.CASTimestampCollapse
