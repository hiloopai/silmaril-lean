module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Prefixes

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.InfiniteScheduler.Memories

/-! # Infinite weak observations
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (State Source Scheduled)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat}
  {q : Nat → State X} {k : Nat → Tick} {m : Nat → Mem}

/-- Project an actual RA or buffered stream at every cut. SC determinism joins the cuts. -/
theorem to_sc {b : RaceLadder.Model} (h : Runs b root q k m) : Runs .sc root q k m :=
  Proofs.to_sc h

/-- Build a single history stream by extending the previously chosen state. -/
theorem to_ra (h : Runs .sc root q k m) : Runs .ra root q k m :=
  Proofs.to_ra h

/-- Immediate propagation gives a coherent TSO execution drained at every cut. -/
theorem to_tso (h : Runs .sc root q k m) :
    Follows MixedScheduler.buffered k (fun n => xembed (m n)) :=
  Proofs.to_tso h

/-- The same infinite control and byte observations exist on all three bases. -/
theorem runs_iff {b : RaceLadder.Model} : Runs b root q k m ↔ Runs .sc root q k m :=
  Proofs.runs_iff

/-- Both online monitors preserve precisely these infinite observations. -/
theorem checked_iff {b : RaceLadder.Model} {p : Policy} :
    Checked b p root q k m ↔ Runs .sc root q k m :=
  Proofs.checked_iff

/-- Finite observations suffice along one fixed control stream with specified byte cuts.
The reconstructed TSO witness may have different flushes from the finite witnesses. -/
theorem cuts_iff {b : RaceLadder.Model} {p : Policy} (ctl : ControlPath root q k) :
    Checked b p root q k m ↔ ∀ n, MixedScheduler.Checked b p root (q 0) (q n) (m 0) (visible k n) (m n) :=
  Proofs.cuts_iff ctl

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler
