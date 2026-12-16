module

public import Silmaril.Machine.MemInterface.V2.Sail.Bulk.SC.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.RA.Thms

/-! # Protected bulk byte loops with interleaved Sail actions -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.BulkWeak

open Silmaril.X86.MemoryModel.Tso V2.X86

abbrev Region := Nat → Prop

structure Covers (R : Region) (c : Bulk.Call) : Prop where
  dst : ∀ i < c.count, R (c.dst+i)
  src : ∀ x, c.op.source = some x → ∀ i < c.count, R (x+i)

def Agree (R : Region) (a b : Mem) : Prop := ∀ x, R x → a x = b x

variable {T S : Type}

abbrev Handler (T S : Type) := Control.Handler x86Interface T (XEvent T) S

/-- Keep the command, reply and observable byte together. -/
def Read (H : Handler T S) (t : T) (a : Nat) (b : Byte) : S → S → Prop :=
  H t (.read 1 0 ⟨readAcc, BitVec.ofNat 64 a, ()⟩)
    (.ok ⟨fun _ => UInt8.ofBitVec b, Fin.elim0⟩) (.load t a [b])

def Write (H : Handler T S) (t : T) (a : Nat) (b : Byte) : S → S → Prop :=
  H t (.write 1 0 ⟨writeAcc, BitVec.ofNat 64 a, ()⟩
    (fun _ => UInt8.ofBitVec b) Fin.elim0) (.ok ()) (.store t a [b])

/-- Peer loads and stores may have arbitrary sizes. All their bytes
must be outside the protected set. No RMW is a plain Sail access. -/
def Away (R : Region) : XEvent T → Prop
  | .load _ a bs | .store _ a bs => ∀ x, R x → ¬ RA.InSpan a bs.length x
  | .fence _ => True
  | .rmw .. => False

/-- One peer request or independent environment step. -/
def Frame (H : Handler T S) (env : S → S → Prop) (R : Region) (t : T) (s u : S) : Prop :=
  env s u ∨ ∃ j c r e, j ≠ t ∧ Away R e ∧ H j c r e s u

abbrev Gap (H : Handler T S) (env : S → S → Prop) (R : Region) (t : T) :=
  Relation.ReflTransGen (Frame H env R t)

/-- The temporary byte survives intervening actions between load and store. -/
def iteration (H : Handler T S) (gap : S → S → Prop) (t : T) (c : Bulk.Call)
    (i : Nat) (s u : S) : Prop :=
  ∃ a b v w, gap s a ∧
    (match c.op.source with
     | none => (c.op.input some).get (fun _ => none) i = some b ∧ v = a
     | some x => Read H t (x+i) b a v) ∧
    gap v w ∧ Write H t (c.dst+i) b w u

/-- A completed loop with a final interval for propagation or peer activity.
Its control order is the same as Bulk.SC.execution. -/
def Run (H : Handler T S) (gap : S → S → Prop) (t : T) (c : Bulk.Call) (s u : S) : Prop :=
  ∃ v, Bulk.Chain (iteration H gap t c) ((c.op.input some).backward c.dst) 0 c.count s v ∧
    gap v u

/-- The normal bulk reply and abstract endpoint, restricted to the
protected addresses. Actual contents outside R need not match. -/
def Returns (R : Region) (policy : T → Mem → Bulk.Policy) (t : T) (c : Bulk.Call)
    (initial final : Mem) : Prop :=
  ∃ h, (Bulk.SC.port policy).spec t c initial = some (.ok c.dst, h) ∧ Agree R final h

/-- Pending writes from peers must miss R. The issuer may forward its own writes. -/
def Clear (R : Region) (t : T) (s : XState T) : Prop :=
  ∀ j, j ≠ t → ∀ w ∈ s.buffer j, ∀ x, R x → ¬ RA.InSpan w.1 w.2.length x

/-- A lower bound sufficient to force current reads and latest stores. -/
def Seen (R : Region) (t : T) (s : RA.State T) : Prop :=
  ∀ x, R x → s.latest x ≤ s.view t x

variable [DecidableEq T]

abbrev TsoRun (R : Region) (t : T) := Run Control.tso (Gap Control.tso XFlush R t) t
abbrev RaRun (R : Region) (t : T) := Run RA.handler (Gap RA.handler RA.noEnv R t) t

end Silmaril.Machine.MemInterface.V2.Sail.BulkWeak
