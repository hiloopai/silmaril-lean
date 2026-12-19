module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Defs

/-! # Two simultaneously enabled children of a typed SSA program

Independent Silmaril example in both of Neel Krishnaswami's typed calculi.
The address and thread replies are chosen by the runs. -/

@[expose] public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers

open _root_.SSA (Thr St Val)
open _root_.SSA.RAV (Views wr)
open LifetimeOwnership (Event Cell Cut Offer Calls Ledger)
open Silmaril.X86.MemoryModel.Tso (Execution Byte Mem)
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X]

abbrev T (S : SSA.ActSig) := Program S (Val Nat)

variable {S : SSA.ActSig}
def doneChild : T S := SSA.Tree.node ⟨.inr .stop, .unit⟩ PEmpty.elim
def joinAt (j : Nat) (r : T S) : T S := SSA.Tree.node ⟨.inr .join, j⟩ fun _ => r
def forkAt (w : T S) (κ : Nat → T S) : T S :=
  SSA.Tree.node ⟨.inr .fork, .unit⟩ (Sum.elim κ (fun _ => w))
def joins (i j : Nat) (r : T S) := joinAt i (joinAt j r)
def fork2 (x y r : T S) := forkAt x fun i => forkAt y fun j => joins i j r

namespace DesignatedCode
open _root_.SSA Designated Designated.SC.Std
open Designated.Ref (CTm)
open SSA.Std (SEOpD16 numTD16 SBase)
def program : CTm (thr Nat) [] .nil (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.alloc (numTD16 0) (.op SEOpD16.alloc (numTD16 0)
    (.fork (cellF (.s .z) 0) (cellF (.s .z) 2)
      (.op SEOpD16.write (.pair (.var (.s .z)) (numTD16 1))
        (.op SEOpD16.write (.pair (.var (.s (.s .z))) (numTD16 2)) (.app .stoup .unit)))
      (.fork (cellF (.s .z) 0) (cellF (.s .z) 3)
        (.op SEOpD16.write (.pair (.var (.s .z)) (numTD16 3)) (.app .stoup .unit))
        (.join (.var (.s .z)) (.join (.var .z)
          (.op SEOpD16.read (.var (.s (.s (.s .z))))
            (.op SEOpD16.free (.var (.s (.s (.s .z))))
              (.op SEOpD16.free (.var (.s (.s (.s (.s (.s .z))))))
                (.app .stoup (.var (.s (.s .z))))))))))))

def ret (a b : Nat) : T RAVLifetime.Sig :=
  SSA.Tree.node ⟨.inl .read, a⟩ fun v => SSA.Tree.node ⟨.inl .free, b⟩ fun _ =>
    SSA.Tree.node ⟨.inl .free, a⟩ fun _ => .ret v
def body (a b : Nat) : T RAVLifetime.Sig :=
  fork2 (ravStore a 1 (ravStore a 2 doneChild)) (ravStore b 3 doneChild) (ret a b)

def alloc (κ : Nat → T RAVLifetime.Sig) : T RAVLifetime.Sig :=
  SSA.Tree.node ⟨.inl .alloc, value 0⟩ κ

end DesignatedCode

namespace LegacyCode
open _root_.SSA Ref Std
def program : CTm (thr Nat) [] (.arr (Ty.base SBase.val)) .reg :=
  .op SEOp.alloc (numT 0) (.op SEOp.alloc (numT 0)
    (.fork (cellF (.s .z) 0) (cellF (.s .z) 2)
      (.op SEOp.write (.pair (.var (.s .z)) (numT 1))
        (.op SEOp.write (.pair (.var (.s (.s .z))) (numT 2)) (.app .stoup .unit)))
      (.fork (cellF (.s .z) 0) (cellF (.s .z) 3)
        (.op SEOp.write (.pair (.var (.s .z)) (numT 3)) (.app .stoup .unit))
        (.join (.var (.s .z)) (.join (.var .z)
          (.op SEOp.read (.var (.s (.s (.s .z))))
            (.op SEOp.free (.var (.s (.s (.s .z))))
              (.op SEOp.free (.var (.s (.s (.s (.s (.s .z))))))
                (.app .stoup (.var (.s (.s .z))))))))))))

def ret (a b : Nat) : T Legacy :=
  SSA.Tree.node ⟨.inl (.inl .read), a⟩ fun v => SSA.Tree.node ⟨.inl (.inl .free), b⟩ fun _ =>
    SSA.Tree.node ⟨.inl (.inl .free), a⟩ fun _ => .ret v
def body (a b : Nat) : T Legacy :=
  fork2 (legacyStore a 1 (legacyStore a 2 doneChild)) (legacyStore b 3 doneChild) (ret a b)

def alloc (κ : Nat → T Legacy) : T Legacy :=
  SSA.Tree.node ⟨.inl (.inl .alloc), value 0⟩ κ

end LegacyCode

open _root_.SSA.Nom

def first : Cell := ⟨8, 0⟩
def second : Cell := ⟨9, 1⟩
/-- Bind both cells before launching either worker. -/
def prelude : List Event :=
  [.alloc 0 first 0, .alloc 0 second 0, .sync 0 (.spawn 20), .sync 0 (.spawn 21)]
def pair : Workers Bool where
  id i := if i then 21 else 20
  cell i := if i then second else first
  pos := by decide
  workers := by decide
  cells := by decide

def tasks : Streams Bool := fun i => if i then [3] else [1, 2]

section
variable {S : SSA.ActSig} [∀ k, Nominal Nat (S.Arg k)] [∀ k, Nominal Nat (S.Ret k)]

def one (x y r : T S) := (St.init (forkAt y (fun j => joins 20 j r)) : St Nat S (Val Nat)).addThr 20 x
def two (x y r : T S) := ((one x y r).setTree Thr.main (joins 20 21 r)).addThr 21 y

end

namespace DesignatedCode
def worker₁ := ravStore 8 1 (ravStore 8 2 (doneChild : T Sig))
def worker₂ := ravStore 9 3 (doneChild : T Sig)
def running := two worker₁ worker₂ (ret 8 9)

end DesignatedCode

namespace LegacyCode
open MixedScheduler (parent)
open RaceUB.Protocol (World)

def worker₁ := legacyStore 8 1 (legacyStore 8 2 (doneChild : T Legacy))
def worker₂ := legacyStore 9 3 (doneChild : T Legacy)
def running := two worker₁ worker₂ (ret 8 9)

def source : Cut (Val Nat) :=
  ⟨MixedScheduler.site (SSA.RAModelBridge.start 0 (program.den .unit) (SSA.RAV.erase SSA.FMap.empty)),
    parent, ⟨{}, ∅⟩⟩
def entry : Cut (Val Nat) :=
  ⟨⟨St.init (alloc (fun a => alloc (body a))), {0}⟩, parent, ⟨{}, ∅⟩⟩

def l₁ := entry.ledger.next (.alloc 0 first 0)
def l₂ := l₁.next (.alloc 0 second 0)
def activate (w : World Nat) (j : Nat) := { w with status := Function.update w.status j .active }
def opened : Cut (Val Nat) :=
  ⟨⟨running, entry.site.known ∪ {8} ∪ {9} ∪ {20} ∪ {21}⟩, activate (activate parent 20) 21, l₂⟩

end LegacyCode

open _root_.SSA (FMap)

def blank := initial .zero FMap.empty
def clock : Time := ⟨1, by decide⟩
def aOnly := blank.stamp 0 8 0 clock
def cells := aOnly.stamp 0 9 0 clock
def loaded := (cells.spawn 0 20).spawn 0 21

def emptyHeap := LegacyCode.entry.ledger.heap (fun _ => none)

/-- The two empty entries agree byte for byte. -/
theorem initial_agreement : SchedulerRA.agrees emptyHeap.bytes (SSA.RAV.erase SSA.FMap.empty) := by
  rw [SSA.RAV.erase_empty]
  intro a
  rfl

def fromRAV : RAVState (Val Nat) := (DesignatedCode.running, loaded)
def fromSail (m : Mem) : SailState (Val Nat) := (LegacyCode.opened, LegacyCode.opened.ledger.heap m)

abbrev V := Val Nat
def spent : Streams Bool := fun _ => []
def cleanup : List Event :=
  [.sync 20 .finish, .sync 21 .finish, .sync 0 (.join 20), .sync 0 (.join 21),
   .read 0 first 2, .free 0 second, .free 0 first, .sync 0 .finish]

/-- Collect both returned views before removing the bytes from history. -/
def finalData (z : Data) : Data := remove (remove ((z.join 0 20).join 0 21) 9) 8

def erasedHeap : Alloc.Heap := ⟨fun _ => none, ⟨[], 2⟩⟩

def word (ps : List (Bool × Byte)) := prelude ++ (ps.map fun p => (pair.put p).event) ++ cleanup

/-- A reached two-worker cut with this allocator backing. -/
def start (m : Mem) : Prop :=
  Coupled LegacyCode.source emptyHeap (SSA.RAGhostFree.target DesignatedCode.program) blank prelude
    LegacyCode.opened (fromSail m).2 DesignatedCode.running loaded

/-- The same endpoint completes the cleanup from this cut and the entire typed run. -/
def Finish (ps : List (Bool × Byte)) (u : SailState V) (v : RAVState V) : Prop :=
  ∃ q τ, Coupled u.1 u.2 v.1 v.2 cleanup q erasedHeap τ (finalData v.2) ∧
    Coupled LegacyCode.source emptyHeap (SSA.RAGhostFree.target DesignatedCode.program) blank (word ps)
      q erasedHeap τ (finalData v.2) ∧
    q.site.pool.Done (value 2) ∧ τ.Done (value 2) ∧ (finalData v.2).mem = SSA.FMap.empty

/-- Each worker performs all its stores in program order. -/
def Full (ps : List (Bool × Byte)) := stream false ps = [1, 2] ∧ stream true ps = [3]

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers
