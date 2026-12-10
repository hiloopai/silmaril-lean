module

public import Silmaril.Machine.MemInterface.Logged.Defs
public import Silmaril.Machine.MemInterface.V2.X86.Bridge.Defs

/-! # One-byte Sail V2 requests on mapped memory -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.Logged.Byte

open V2.X86 V2.Free V2.StepCat
open Silmaril.X86.MemoryModel.Tso (Mem writeMem)

/-- Select only canonical data descriptors with one byte and no tags. -/
def ordinary : V2.Cmd x86Config → Prop
  | .read n nt req => n = 1 ∧ nt = 0 ∧ req.accessKind = readAcc
  | .write n nt req _ _ => n = 1 ∧ nt = 0 ∧ req.accessKind = writeAcc
  | .barrier _ => False

abbrev ram := x86Interface.select ordinary

def read (a : BitVec 64) : ram.Cmd :=
  ⟨.read 1 0 ⟨readAcc, a, ()⟩, rfl, rfl, rfl⟩

def write (a : BitVec 64) (b : UInt8) : ram.Cmd :=
  ⟨.write 1 0 ⟨writeAcc, a, ()⟩ (fun _ => b) Fin.elim0, rfl, rfl, rfl⟩

/-- A hole aborts either access without changing the heap. The x86 bridge
instead permits stores to create mappings. -/
def mapped : StepModel ram where
  State := Mem
  step m
    | ⟨.read _ _ req, _⟩ =>
        match m req.address.toNat with
        | none => (.error (), m)
        | some b => (.ok ⟨fun _ => Bridge.byteToUInt8 b, fun _ => false⟩, m)
    | ⟨.write n _ req data _, _⟩ =>
        match m req.address.toNat with
        | none => (.error (), m)
        | some _ => (.ok (), writeMem m req.address.toNat (Bridge.dataToBytes n data))
    | ⟨.barrier _, h⟩ => False.elim h

inductive Access where
  | read (addr : Nat)
  | write (addr : Nat)
  deriving DecidableEq

/-- Only successful accesses contribute locations. The trace still carries
the complete commands, values and aborts. -/
def observe : Exchange ram → Option Access
  | ⟨⟨.read _ _ req, _⟩, .ok _⟩ => some (.read req.address.toNat)
  | ⟨⟨.write _ _ req _ _, _⟩, .ok _⟩ => some (.write req.address.toNat)
  | _ => none

/-- These two clients turn an abort into FAIL with the attempted access as reason. -/
def load (a : BitVec 64) : FreeI ram (Outcome Access UInt8) :=
  .request (read a) fun
    | .ok r => .ret (.ok (.ok (r.bytes 0)))
    | .error _ => .ret (.ok (.error (.read a.toNat)))

def store (a : BitVec 64) (b : UInt8) : FreeI ram (Outcome Access Unit) :=
  .request (write a b) fun
    | .ok _ => .ret (.ok (.ok ()))
    | .error _ => .ret (.ok (.error (.write a.toNat)))

end Silmaril.Machine.MemInterface.Logged.Byte
