module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Protocol.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Thms

/-! # Sail RA with explicit synchronization -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Protocol

open Silmaril.X86.MemoryModel.Tso

variable {T Q : Type}

/-- The original RA machine and one publication view per mutex. -/
structure RAState (T : Type) where
  bytes : RA.State T
  mutex : Nat → RA.View

def RAState.embed (s : RA.State T) : RAState T := ⟨s, fun _ _ => 0⟩

def RAState.view (s : RAState T) : Channel T → RA.View
  | .thread t => s.bytes.view t
  | .mutex k => s.mutex k

/-- Each noninitial byte has a covering write whose HB successors
have caught up with the current modification-order maximum. -/
def Tracks (h : History T) (s : RAState T) (x : Nat) : Prop :=
  s.bytes.latest x = 0 ∨
    ∃ m ∈ h, writes m.event = true ∧ Covers m.event x ∧
      ∀ c, m.seen c = true → s.bytes.latest x ≤ s.view c x

variable [DecidableEq T]

/-- Import the source's view into the destination. The shared bytes,
modification timestamps and views of unrelated channels are unchanged. -/
def RAState.transfer (s : RAState T) (src dst : Channel T) : RAState T :=
  let v := RA.join (s.view dst) (s.view src)
  match dst with
  | .thread t => { s with bytes := { s.bytes with view := Function.update s.bytes.view t v } }
  | .mutex k => { s with mutex := Function.update s.mutex k v }

/-- Protocol legality is checked independently by `schedule`. -/
inductive RAStep : RAState T → Action T → RAState T → Prop
  | mem (s : RAState T) {e b} (h : RA.Step s.bytes e b) :
      RAStep s (.mem e) { s with bytes := b }
  | sync (s : RAState T) (t : T) (op : Sync T) :
      RAStep s (.sync t op) (s.transfer (op.edge t).1 (op.edge t).2)

/-- Synchronized RA observes the same typed control and protocol endpoints
and same action word as `Protocol.Runs`. -/
def RARuns (P : Control.Program (extended T) T Q) (q q' : Q × World T)
    (m : Mem) (es : List (Action T)) (u : Mem) : Prop :=
  Visible.Runs (schedule P) q es q' ∧
    ∃ s, Execution RAStep (RAState.embed (RA.initial m)) es s ∧ RA.finalMem s.bytes = u

end Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Protocol
