module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Streams

/-!
# Byte ownership at Neel Krishnaswami's concurrent SSA scheduler

New interpretation of *ssa-v2*'s standard pool parts, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership

open _root_.SSA Nom Pool RAModelBridge
open Silmaril.X86.MemoryModel.Tso MixedScheduler RaceUB

abbrev Piece := Part Nat (Heap Nat) (Std.Fml Nat)

/-- Stopped children keep their channel until join. A free lock has its own channel. -/
def channel : Owner Nat → Channel Nat
  | .inl t => .thread t
  | .inr k => .mutex k

variable {X : Type} [Nominal Nat X]

/-- Every address of each active source part has the corresponding Sail permission.
Unallocated addresses, the frame and unused results impose no constraint. -/
def Accounts (s : Parts Nat X) (g : Piece) (o : Rights) : Prop :=
  ∀ i t, owner i = some t → ∀ x ∈ (s.part g i).1.dom, o x = channel t

/-- These two private scheduler actions give no edge in the Sail protocol. -/
def persistentLocks (a : InfiniteScheduler.Sig.Act) : Prop :=
  a.kind ≠ .inr .newlock ∧ a.kind ≠ .inr .destroy

/-- Exclude changes to the set of locks in the remaining source trees. -/
def Static (q : Site X) : Prop :=
  ∀ i c, q.pool.tree i = some c → SSA.Machine.Acts persistentLocks c

/-- The pinned relation on parts with the scheduler's ordinary finite name bounds. -/
structure SourceAt (root : Nat) (q : Site X) (w : Heap Nat) (g : Piece)
    (D : Finset Nat) (s : Parts Nat X) : Prop where
  rel : Pool.Rel (Std.model Nat).Mt (Std.thr Nat).sem root g D q.pool w s
  known : D ⊆ q.known
  supports : Supports (↑q.known : Set Nat) s
  heap : supp w ⊆ q.known

/-- Couple exact numeric bytes to the source parts at a cut. -/
def At (root : Nat) (q : Site X) (m : Mem) (o : Rights) : Prop :=
  ∃ w g D s, SchedulerRA.agrees m w ∧ SourceAt root q w g D s ∧ Accounts s g o

/-- Insert the permissions without changing control, replies or protocol state. -/
def label (q : InfiniteScheduler.RawState X) (o : Rights) : MixedScheduler.State X :=
  ((q.1, o), q.2)

/-- The existing three scheduler memories, including undrained TSO cuts. -/
abbrev Store : RaceLadder.Model → Type
  | .sc => Mem
  | .ra => Protocol.RAState Nat
  | .tso => XState Nat

def origin : (b : RaceLadder.Model) → Mem → Store b
  | .sc, u => u
  | .ra, u => Protocol.RAState.embed (RA.initial u)
  | .tso, u => xembed u

def step : (b : RaceLadder.Model) → Store b → Action Nat → Store b → Prop
  | .sc => Protocol.step
  | .ra => Protocol.RAStep
  | .tso => buffered

/-- At undrained cuts include the pending bytes of each current owner. -/
def observe : (b : RaceLadder.Model) → Rights → Store b → Mem
  | .sc, _, u => u
  | .ra, _, s => RA.finalMem s.bytes
  | .tso, o, s => overlay o s

end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership
