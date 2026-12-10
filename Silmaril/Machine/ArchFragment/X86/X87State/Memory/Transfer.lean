module

public import Silmaril.Machine.ArchFragment.X86.X87State.Pure.Defs
public import Silmaril.Machine.MemInterface.V2.X86.Bridge.Defs
public import Silmaril.Machine.MemInterface.Logged.Regions.Defs

/-! # Resumable x87 operand transfers on the Sail x86 interface -/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X87State

open Silmaril.X86 (Byte Word)
open Silmaril.X86.Features.Fpu (ofLe)
open MemInterface MemInterface.V2.X86 MemInterface.V2.X86.Bridge

abbrev Tree := V2.Free.FreeI x86Interface Outcome

/-- The instruction decides whether to issue an access and what success commits.
No successor is installed before the last successful reply. -/
inductive Transfer where
  | done (o : Outcome)
  | read (size : Nat) (next : Nat → Outcome)
  | write (bytes : List Byte) (next : Outcome)

def dataFault : Outcome := .error (.fault .dataFault)

abbrev readCmd (a : Word) (n : Nat) : x86Interface.Cmd :=
  .read n 0 ⟨readAcc, a, ()⟩

abbrev writeCmd (a : Word) (bs : List Byte) : x86Interface.Cmd :=
  .write bs.length 0 ⟨writeAcc, a, ()⟩ (bytesToReadResult bs rfl).bytes Fin.elim0

/-- The expected traffic at whole-range granularity. -/
def Transfer.command (t : Transfer) (a : Word) : Option x86Interface.Cmd :=
  match t with
  | .done _ => none
  | .read n _ => some (readCmd a n)
  | .write bs _ => some (writeCmd a bs)

def readRange (a : Word) (n : Nat) (k : List Byte → Tree) : Tree :=
  .request (readCmd a n) fun
    | .error _ => .ret dataFault
    | .ok r => k (readResultToBytes n r)

def writeRange (a : Word) (bs : List Byte) (k : Tree) : Tree :=
  .request (writeCmd a bs) fun
    | .error _ => .ret dataFault
    | .ok _ => k

/-- Whole operand or an explicit interior cut after a byte prefix.
Cuts that would wrap the address space or leave an empty part are ignored. -/
inductive Access where
  | whole
  | cut (bytes : Nat)

def Access.splitAt (g : Access) (a : Word) (n : Nat) : Option Nat :=
  match g with
  | .whole => none
  | .cut k => if 0 < k ∧ k < n ∧ a.toNat + n ≤ 2^64 then some k else none

/-- Only the whole-range interpretation is used by the concrete bridge. -/
def Transfer.lower (t : Transfer) (g : Access) (a : Word) : Tree :=
  match t with
  | .done o => .ret o
  | .read n k =>
    match g.splitAt a n with
    | none => readRange a n fun bs => .ret (k (ofLe bs))
    | some i =>
      readRange a i fun lo =>
        readRange (a + BitVec.ofNat 64 i) (n - i) fun hi => .ret (k (ofLe (lo ++ hi)))
  | .write bs k =>
    match g.splitAt a bs.length with
    | none => writeRange a bs (.ret k)
    | some i =>
      writeRange a (bs.take i) (writeRange (a + BitVec.ofNat 64 i) (bs.drop i) (.ret k))

end Silmaril.Machine.ArchFragment.X87State
