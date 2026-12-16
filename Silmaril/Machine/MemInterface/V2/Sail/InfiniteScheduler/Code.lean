module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Syntax

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.InfiniteScheduler.Code

/-! # Checking pending erased tree nodes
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

omit [SSA.Nom.Nominal Nat X] in
/-- Require ownership at data nodes and check every continuation. -/
theorem protected_node :
    Protected lock held (SSA.Tree.node a f) ↔
      (dataNode a.kind → held) ∧ ∀ r, Protected lock (after lock held a.kind a.arg) (f r) :=
  Proofs.protected_node

omit [SSA.Nom.Nominal Nat X] in
/-- Return nodes have no accesses. -/
theorem protected_ret (x : X) : Protected lock held (SSA.Tree.ret x) :=
  Proofs.protected_ret x

/-- Initialize a single main from a root reservation and the syntax check. -/
theorem initial (reserved : root ∈ s.known) (alone : s.pool.thr.dom = ∅)
    (check : Protected lock false s.pool.main.1) : Invariant root lock (s, w) :=
  Proofs.initial reserved alone check

/-- An offered access holds the designated mutex before any reply is tested. -/
theorem access {e : XEvent Nat} (inv : Invariant root lock (s, w)) (h : Issue root s (.mem e) z) :
    w.owner lock = some e.thread :=
  Proofs.access inv h

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler
