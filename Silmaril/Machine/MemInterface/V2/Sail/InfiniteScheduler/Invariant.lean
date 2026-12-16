module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Code

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.InfiniteScheduler.Invariant

/-! # Preservation across actual pool updates
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (Site Issue Local)
open _root_.SSA (St Thr)
open SSA.Pool (tid)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}
  {s z : Site X} {i : Thr Nat} {w v : Protocol.World Nat}
  {held : Bool} {a : Sig.Act} {f : Sig.R a → SchedulerRA.Tree X}

/-- Private lock lifetime ticks preserve the tree check. -/
theorem local_preserves {t : Nat} (inv : Invariant root lock (s, w)) (go : Local root s t z) :
    Invariant root lock (z, w) :=
  Proofs.local_preserves inv go

/-- Every byte reply preserves protection, even before memory feasibility is known. -/
theorem mem_preserves {e : XEvent Nat} (inv : Invariant root lock (s, w)) (go : Issue root s (.mem e) z) :
    Invariant root lock (z, w) :=
  Proofs.mem_preserves inv go

/-- Fork checks both branches. Distinct live thread IDs keep peer ownership facts valid. -/
theorem sync_preserves {t : Nat} {op : Sync Nat} (inv : Invariant root lock (s, w))
    (node : Issue root s (.sync t op) z) (go : Protocol.next w t op = some v) :
    Invariant root lock (z, v) :=
  Proofs.sync_preserves inv node go

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler
