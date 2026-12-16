module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Litmus.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionSimulation.Litmus

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Litmus

open Silmaril.X86.MemoryModel.Tso
open Silmaril.X86.MemoryModel.Tso.Litmus (zeroMem)

open Sail.Futex in
/-- TSO compares the pre-store word and can drain after the waiter parks. -/
theorem wait_tso :
    ∃ slots, Visible.Runs (run (tsoModel Unit) XState.memory wait)
      (0, tsoInitial zeroMem) waitWord (2, xembed (writeMem zeroMem 0 [1]), slots) :=
  Proofs.wait_tso

open Sail.Futex in
/-- In RA the same comparison can only mismatch. -/
theorem wait_not_ra (v : RA.State Unit × Slots Unit) :
    ¬ Visible.Runs (run (raModel Unit) RA.finalMem wait) (0, raInitial zeroMem) waitWord (2, v) :=
  Proofs.wait_not_ra v

open Sail.AtomicWord in
/-- A one-byte ordinary store precedes a successful four-byte release exchange. -/
theorem update_sc :
    Visible.Runs (update.run (scModel Unit).handle Control.noEnv) (0, zeroMem)
      updateWord (2, put (writeMem zeroMem 0 [1]) key 0) :=
  Proofs.update_sc

open Sail.AtomicWord in
theorem update_tso :
    Visible.Runs (update.run (tsoModel Unit).handle XFlush) (0, xembed zeroMem)
      updateWord (2, xembed (put (writeMem zeroMem 0 [1]) key 0)) :=
  ExtensionSimulation.AtomicWord.sc_tso update_sc

open Sail.AtomicWord in
/-- In RA the update is disabled because the four source stamps disagree. -/
theorem update_not_ra (v : RA.State Unit) :
    ¬ Visible.Runs (update.run (raModel Unit).handle RA.noEnv)
      (0, RA.initial zeroMem) updateWord (2, v) :=
  Proofs.update_not_ra v

open Sail.AtomicWord.WithFutex in
/-- Match the existing two-thread contended handoff with identical final memory. -/
theorem handoff {m : Mem} {a : Sail.Futex.Addr} (free : Sail.Futex.readWord m a = some 0) :
    ∃ v w, Handoff (Sail.AtomicWord.tsoModel Bool) XState.memory a (xembed m) v ∧
      Visible.Runs (run (Sail.AtomicWord.raModel Bool) RA.finalMem (fragment a).interleave)
        (pcs .start .start, RA.initial m, Sail.Futex.empty) (Visible.events (schedule a))
        (pcs .done .held, w, Sail.Futex.empty) ∧
      RA.finalMem w = v.memory ∧ Sail.Futex.readWord v.memory a = some 2 :=
  Proofs.handoff free

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Litmus
