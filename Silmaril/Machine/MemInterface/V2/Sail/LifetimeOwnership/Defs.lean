module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.Alloc.Thms

/-!
# Initialized byte lifetimes in Neel Krishnaswami's concurrent SSA

New specialization of the pinned scheduler and Sail's generation-checked
allocator. See `NOTICES/KrishnaswamiSSA` and this topic's guide.
-/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership

open Silmaril.X86.MemoryModel.Tso RaceUB MixedScheduler

/-- One full-authority, offset-zero ticket per source cell. -/
structure Cell where
  addr : Nat
  gen : Nat
  deriving DecidableEq

def Cell.block (c : Cell) : Alloc.Block := ⟨⟨c.addr, 1⟩, 1, c.gen⟩
def Cell.ticket (c : Cell) := c.block.ref
def Cell.choice (c : Cell) : Alloc.Choice := { layout := c.block.toLayout }

/-- A successful initialized allocation and a successful free each occupy one turn. -/
inductive Event where
  | alloc (t : Nat) (c : Cell) (v : Byte)
  | read (t : Nat) (c : Cell) (v : Byte)
  | write (t : Nat) (c : Cell) (v : Byte)
  | free (t : Nat) (c : Cell)
  | sync (t : Nat) (op : Sync Nat)

/-- Allocation and free both count as writes. The byte written by free
is a hidden tombstone in the backing history. -/
def Event.action : Event → Action Nat
  | .alloc t c v | .write t c v => .mem (.store t c.addr [v])
  | .read t c v => .mem (.load t c.addr [v])
  | .free t c => .mem (.store t c.addr [0])
  | .sync t op => .sync t op

/-- Losing lifetime information on the backing word must not resurrect a cell. -/
structure Ledger where
  table : Alloc.Table
  retired : Finset Nat := ∅

def Ledger.heap (l : Ledger) (m : Mem) : Alloc.Heap :=
  ⟨fun x => if x ∈ l.retired then none else m x, l.table⟩

/-- Pure metadata checks, independent of memory replies and race detection. -/
def Ledger.admits (l : Ledger) : Event → Prop
  | .alloc _ c _ => c.addr ∉ l.retired ∧ c.gen = l.table.next ∧ l.table.room c.block.toLayout 1
  | .read _ c _ | .write _ c _ | .free _ c =>
    c.addr ∉ l.retired ∧ l.table.lookup c.ticket = some c.block
  | .sync .. => True

def Ledger.next (l : Ledger) : Event → Ledger
  | .alloc _ c _ => ⟨⟨c.block :: l.table.live, l.table.next + 1⟩, l.retired⟩
  | .free _ c =>
    ⟨{ l.table with live := l.table.live.filter fun b => b.generation != c.gen }, insert c.addr l.retired⟩
  | _ => l

/-- The actual Sail calls. Initialization is private, with no intervening turn.
Unwritten reads are rejected. The mutex and thread protocol is checked separately. -/
def Calls (h : Alloc.Heap) (e : Event) (k : Alloc.Heap) : Prop :=
  match e with
  | .alloc _ c v => ∃ u, Alloc.run .generic h c.choice (.malloc64 1) = (.ok (some c.ticket), u) ∧
      Alloc.access .ub u 0 (.store (some c.ticket) v) = (.ok (), k)
  | .free _ c => Alloc.run .generic h {} (.free (some c.ticket)) = (.ok (), k)
  | .read _ c v => Alloc.access .ub h 0 (.load (some c.ticket)) = (.ok v, k)
  | .write _ c v => Alloc.access .ub h 0 (.store (some c.ticket) v) = (.ok (), k)
  | .sync .. => k = h

variable {X : Type} [SSA.Nom.Nominal Nat X]

/-- Consume actual erased SSA nodes. All other visible turns are inherited. -/
inductive Issue (root : Nat) : Site X → Event → Site X → Prop where
  | alloc {q i c b} {κ : Nat → SchedulerRA.Tree X} :
      q.pool.tree i = some (SSA.Tree.node ⟨.inl (.inl SSA.Std.SEOp.alloc), SchedulerRA.value b⟩ κ) →
      c.addr ∉ q.known → c.addr ∉ SSA.Nom.supp q.pool →
      Issue root q (.alloc (SSA.Pool.tid root i) c b)
        ⟨q.pool.setTree i (κ c.addr), q.known ∪ {c.addr}⟩
  | free {q i c} {κ : PUnit → SchedulerRA.Tree X} :
      q.pool.tree i = some (SSA.Tree.node ⟨.inl (.inl SSA.Std.SEOp.free), c.addr⟩ κ) →
      Issue root q (.free (SSA.Pool.tid root i) c) ⟨q.pool.setTree i (κ .unit), q.known⟩
  | read {q z t c b} : MixedScheduler.Issue root q (.mem (.load t c.addr [b])) z →
      Issue root q (.read t c b) z
  | write {q z t c b} : MixedScheduler.Issue root q (.mem (.store t c.addr [b])) z →
      Issue root q (.write t c b) z
  | sync {q z t op} : MixedScheduler.Issue root q (.sync t op) z → Issue root q (.sync t op) z

/-- Control, synchronization and provenance only. No ownership or byte test. -/
structure Cut (X : Type) [SSA.Nom.Nominal Nat X] where
  site : Site X
  world : Protocol.World Nat
  ledger : Ledger

structure Offer (root : Nat) (q : Cut X) (e : Event) (z : Cut X) : Prop where
  issue : Issue root q.site e z.site
  ready : Ready q.world e.action z.world
  admits : q.ledger.admits e
  next : z.ledger = q.ledger.next e

end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership
