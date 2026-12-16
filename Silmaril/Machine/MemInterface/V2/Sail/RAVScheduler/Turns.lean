module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Trees
public import Silmaril.SSA.RAHistoryCompression.Defs

/-! # Labelled turns of Neel Krishnaswami's designated RAV scheduler -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler

open _root_.SSA (Thr)
open SSA.Pool (tid)
open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler
open SchedulerRA (value agrees)

structure Config (X : Type) [SSA.Nom.Nominal Nat X] where
  pool : Pool X
  views : SSA.RAV.Views Nat
  mem : SSA.RAV.Mem Nat

variable {X : Type} [SSA.Nom.Nominal Nat X]

def Config.control (c : Config X) := (c.pool, c.views)

/-- Decode the external Sail ID. The root may never also name a child. -/
def slot (root t : Nat) : Thr Nat := if t = root then Thr.main else .inl t

/-- A free mutex carries the current view. While held, only its owner needs one. -/
def carrier (root lock : Nat) (w : Protocol.World Nat) (v : SSA.RAV.Views Nat) : SSA.RA.View Nat :=
  match w.owner lock with
  | none => v.lock lock
  | some t => v.view (slot root t)

structure Aligned (root lock : Nat) (q : RawState X) (u : Mem) (c : Config X) : Prop where
  code : Matches q.1.pool c.pool
  bytes : agrees u (SSA.RAV.erase c.mem)
  current : SSA.RAV.Cur (carrier root lock q.2 c.views) c.mem

/-- The installed-mutex fragment uses fixed names. All byte writes must be mapped. -/
def Allowed (lock : Nat) (D : Finset Nat) : Tick → Prop
  | .effect _ (.mem (.load _ a [_])) | .effect _ (.mem (.store _ a [_])) => a ∈ D
  | .effect _ (.sync _ (.acquire k)) | .effect _ (.sync _ (.release k)) => k = lock
  | _ => False

/-- Retain the issuer and reply that the unlabelled scheduler forgets.
The data premises are membership in the actual machine results. -/
inductive Turn (root : Nat) : Config X → Tick → Config X → Prop
  | read {c : Config X} {i : Thr Nat} {a : Nat} {b : Byte} {f : SSA.Val Nat → Tree X} {m V} :
      c.pool.tree i = some (SSA.Tree.node ⟨.inl .read, a⟩ f) →
      SSA.RAF.CompactStep c.mem (c.views.view i) (.read a (value b)) m V →
      Turn root c (.effect (tid root i) (.mem (.load (tid root i) a [b])))
        ⟨c.pool.setTree i (f (value b)), c.views.setView i V, m⟩
  | write {c : Config X} {i : Thr Nat} {a : Nat} {b : Byte} {f : PUnit → Tree X} {m V} :
      c.pool.tree i = some (SSA.Tree.node ⟨.inl .write, (a, value b)⟩ f) →
      SSA.RAF.CompactStep c.mem (c.views.view i) (.write a (value b)) m V →
      Turn root c (.effect (tid root i) (.mem (.store (tid root i) a [b])))
        ⟨c.pool.setTree i (f .unit), c.views.setView i V, m⟩
  | acquire {c : Config X} {i : Thr Nat} {k : Nat} {f : PUnit → Tree X} :
      c.pool.tree i = some (SSA.Tree.node ⟨.inr .acquire, k⟩ f) → c.pool.lk.val k = some .free →
      Turn root c (.effect (tid root i) (.sync (tid root i) (.acquire k)))
        ⟨(c.pool.setTree i (f .unit)).setLock k .held,
          (c.views.setView i (c.views.view i ⊔ c.views.lock k)).dropLock k, c.mem⟩
  | release {c : Config X} {i : Thr Nat} {k : Nat} {f : PUnit → Tree X} :
      c.pool.tree i = some (SSA.Tree.node ⟨.inr .release, k⟩ f) → c.pool.lk.val k = some .held →
      Turn root c (.effect (tid root i) (.sync (tid root i) (.release k)))
        ⟨(c.pool.setTree i (f .unit)).setLock k .free, c.views.setLock k (c.views.view i), c.mem⟩

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler
