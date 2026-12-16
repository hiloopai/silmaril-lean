module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Race.Litmus.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionSimulation.RaceLitmus

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Litmus

open Silmaril.X86.MemoryModel.Tso
open Silmaril.X86.MemoryModel.Tso.Litmus (zeroMem)
open ExtensionRace (Fault)

/-- Thread order already orders every pair, for any monitor edges or vocabulary. -/
theorem single_safe {T F Q : Type} {A : Interface.{0, 0}} [DecidableEq T] [Subsingleton T]
    {M : ExtensionRace.Profile A T F} {sync : ExtensionRace.Edges T F}
    {P : Control.Program (Extension.sum V2.X86.x86Interface A) T Q}
    {q : Q} {m : Mem} {p : RaceUB.Policy} : ¬ Fault M sync p P q m :=
  Proofs.single_safe

open ExtensionRace.Futex in
/-- Without a comparison guard, TSO fails to embed even with full race UB. -/
theorem wait_checked_gap (p : RaceUB.Policy) :
    Checked .tso p wait 0 2 zeroMem waitWord (writeMem zeroMem 0 [1]) ∧
      ¬ Checked .ra p wait 0 2 zeroMem waitWord (writeMem zeroMem 0 [1]) :=
  Proofs.wait_checked_gap p

open ExtensionRace.AtomicWord in
/-- Neither policy hides the split-stamp counterexample. -/
theorem update_checked_gap (p : RaceUB.Policy) :
    let u := Sail.AtomicWord.put (writeMem zeroMem 0 [1]) key 0
    Checked .sc p update 0 2 zeroMem updateWord u ∧
      Checked .tso p update 0 2 zeroMem updateWord u ∧
      ¬ Checked .ra p update 0 2 zeroMem updateWord u :=
  Proofs.update_checked_gap p

open ExtensionRace.WithFutex Sail.AtomicWord.WithFutex in
/-- One common heap and event word across all six checked interpretations. -/
theorem checked_handoff {m : Mem} {a : Sail.Futex.Addr} (free : Sail.Futex.readWord m a = some 0) :
    ∃ u, Sail.Futex.readWord u a = some 2 ∧
      ∀ b p, Checked b p (fragment a).interleave (pcs .start .start) (pcs .done .held)
        m (Visible.events (schedule a)) u :=
  Proofs.checked_handoff free

open ExtensionRace.WithFutex

theorem mixed_sep : Separated (· = channel) mixed := Proofs.mixed_sep

/-- A waiter has an undrained payload write. The CAS issuer can still act. -/
theorem pending_prefix :
    ∃ v, Visible.Runs (ExtensionRace.run (profile Bool .tso) mixed)
      (0, Sail.Futex.tsoInitial zeroMem) pre (3, v) ∧
      v.1.buffer false ≠ [] ∧ v.2 false = .pending channel ∧ v.2 true = .idle :=
  Proofs.pending_prefix

/-- Reservation gives no race-freedom guarantee for the remaining ordinary bytes. -/
theorem mixed_fault :
    Fault (profile Bool .tso) sync .writesOnly mixed 0 zeroMem ∧
      Fault (profile Bool .ra) sync .writesOnly mixed 0 zeroMem :=
  Proofs.mixed_fault

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Litmus
