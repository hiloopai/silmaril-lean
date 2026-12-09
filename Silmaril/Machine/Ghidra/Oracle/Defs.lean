module

public import Silmaril.Machine.Ghidra.Oracle.Snapshot
public import Silmaril.Machine.Ghidra.Oracle.Binding

@[expose] public section

namespace Silmaril.Machine.Ghidra.Oracle

/-- Data byte map, independent of the instruction image. Missing bytes fail.
No reached row writes data, so execution threads the same map throughout. -/
abbrev Memory := Nat → Option UInt8

def readLE (mem : Memory) : List Nat → Option Nat
  | [] => some 0
  | a :: as => do
    let b ← mem a
    let hi ← readLE mem as
    return b.toNat + 256 * hi

def stack : List Nat := [8, 9, 10, 11, 12, 13, 14, 15]

/-- The specialized RET domain uses the lower canonical half. -/
def Linked (mem : Memory) (link : Nat) : Prop :=
  readLE mem stack = some link ∧ link < 2^47

inductive Failure where
  | wrongImage | stopped | outsideProfile | unreadable | badLink | exhausted
  deriving Repr, DecidableEq

inductive Retirement where
  | next (s : Registers)
  | returned (s : Registers)
  deriving Repr, DecidableEq

/-- Use a row only within its word domain. Read data only on demand. -/
def step (mem : Memory) (s : Registers) : Except Failure Retirement :=
  if s.di ≥ 2^64 ∨ s.ax ≥ 2^64 then .error .outsideProfile else
  match summary s with
  | none => .error .outsideProfile
  | some row =>
    match row.effect with
    | .next t => .ok (.next t)
    | .ret addresses finish =>
      match readLE mem addresses with
      | none => .error .unreadable
      | some link =>
        if link < 2^47 then .ok (.returned (finish link)) else .error .badLink

/-- Fuel counts retired instructions, including RET. -/
def execute (mem : Memory) : Nat → Registers → Except Failure Registers
  | 0, _ => .error .exhausted
  | n + 1, s =>
    match step mem s with
    | .error e => .error e
    | .ok (.next t) => execute mem n t
    | .ok (.returned t) => .ok t

def entry (x ax : UInt64) (zf : Bool) : Registers :=
  ⟨0, 8, x.toNat, ax.toNat, zf⟩

@[simp] theorem image_matches : (image != lengthBytes) = false := rfl

/-- The table specializes exactly one immutable image and a healthy machine. -/
def invoke (bytes : List UInt8) (mem : Memory) (fuel : Nat) (x ax : UInt64)
    (zf : Bool) (ms fault := false) : Except Failure Registers :=
  if bytes != lengthBytes || bytes != image then .error .wrongImage else
  if ms || fault then .error .stopped else
  execute mem fuel (entry x ax zf)

/-- Common observation with the Ghidra function profile. -/
def observe (mem : Memory) (t : Registers) : UInt64 × Memory :=
  ((t.ax % 2^32).toUInt64, mem)

end Silmaril.Machine.Ghidra.Oracle
