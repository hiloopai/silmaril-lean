module

public import Silmaril.SSA.CASTimestampCollapse.Initialization.Defs
import Silmaril.Proofs.SSA.CASTimestampCollapse.Initialization

/-! Initialization on Neel Krishnaswami's physical atomic RA scheduler. -/

public section
namespace SSA.CASTimestampCollapse

open Nom RAV CASViewRefinement
variable {A : Type}

theorem Clocked.empty (v : Views A) : Clocked v FMap.empty :=
  ⟨Atomic.chain_empty, fun _ _ e => by cases e⟩

variable [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]
  {c d : Config A X} {m n : Mem A} {B : Finset A}

/-- Every physical step preserves the clock bounds and consecutive histories. -/
theorem Clocked.step (h : Clocked c.2 m) (st : RPoolStep (Atomic.mach A) c m B d n) :
    Clocked d.2 n :=
  Proofs.clocked_step h st

/-- Apply to `Clocked.empty` for every finite prefix from empty memory.
Neither reachable safety nor ghost ownership is needed. -/
theorem Clocked.reaches (h : Clocked c.2 m) (hr : RPoolReaches (Atomic.mach A) c m d n) :
    Clocked d.2 n :=
  Proofs.clocked_reaches h hr

end SSA.CASTimestampCollapse
