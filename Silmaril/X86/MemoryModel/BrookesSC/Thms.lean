module

public import Silmaril.X86.MemoryModel.BrookesSC.Defs
public import Silmaril.Semantics.Brookes.Defs
import Silmaril.Proofs.X86.MemoryModel.BrookesSC.Basic

/-!
# SC heaps and Brookes SC stores: theorems

In the homogeneous lock-free world `world Tid Addr Val`, the SC heap step
`Silmaril.Memory.SC.Step` and the Brookes SC store step
`Silmaril.Logic.BrookesSC.Concrete.Store.step` agree event by event, and SC
executions are exactly interference-free Brookes runs (`Silmaril.Semantics.Brookes.Runs`)
of the corresponding store transitions. Proofs are in
`Silmaril.Proofs.X86.MemoryModel.BrookesSC.Basic`.

Not covered: heterogeneous worlds (per-cell value types), mutexes and external
operations, and the saturated trace sets of `Behavior` beyond single completions.
-/

public section

namespace Silmaril.X86.MemoryModel.BrookesSC

open Silmaril.Logic.BrookesSC Silmaril.Logic.BrookesSC.Concrete Silmaril.Semantics.Brookes

universe u

variable {Tid Addr Val : Type u}

/-- Every store of the lock-free world is `storeOf` its memory. -/
theorem eq_storeOf (s : Store (world Tid Addr Val)) : s = storeOf s.memory :=
  Proofs.eq_storeOf s

variable [DecidableEq Tid] [DecidableEq Addr]

/-- One SC event: the Brookes store transition is the SC heap step. -/
theorem eventTrans_iff {h : Addr → Val} {e : Silmaril.Memory.Event Tid Addr Val}
    {s' : Store (world Tid Addr Val)} :
    EventTrans e (storeOf h) s' ↔ ∃ h', Silmaril.Memory.SC.Step h e h' ∧ s' = storeOf h' :=
  Proofs.eventTrans_iff

/-- **Runs.** SC executions are exactly the interference-free Brookes runs whose
transitions are the events' store transitions. -/
theorem execution_iff_runs {h h' : Addr → Val} {es : List (Silmaril.Memory.Event Tid Addr Val)} :
    Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h' ↔
      ∃ tr, Runs (storeOf h) tr (storeOf h') ∧
        List.Forall₂ (fun e (p : Transition (Store (world Tid Addr Val))) => EventTrans e p.1 p.2)
          es tr :=
  Proofs.execution_iff_runs

/-- The load primitive's behaviour completes exactly as the SC load (either mode). -/
theorem load_completes_iff {h h' : Addr → Val} {t : Tid} {m : AccessMode} {x : Addr} {v : Val} :
    (primitive (W := world Tid Addr Val) (.load t m x)).completes (storeOf h) (storeOf h') v ↔
      Silmaril.Memory.SC.Step h (.load t x v) h' :=
  Proofs.load_completes_iff

/-- The store primitive's behaviour completes exactly as the SC store (either mode). -/
theorem store_completes_iff {h h' : Addr → Val} {t : Tid} {m : AccessMode} {x : Addr} {v : Val} :
    (primitive (W := world Tid Addr Val) (.store t m x v)).completes (storeOf h) (storeOf h') ⟨⟩ ↔
      Silmaril.Memory.SC.Step h (.store t x v) h' :=
  Proofs.store_completes_iff

end Silmaril.X86.MemoryModel.BrookesSC
