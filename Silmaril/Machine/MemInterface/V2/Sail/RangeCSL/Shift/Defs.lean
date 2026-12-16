module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent.Thms

/-! # A symbolic right shift of an ordinary private buffer -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Shift

open Bulk.SSA
open Silmaril.Isotope.LambdaSSA.Semantics (Env)
open Silmaril.Sail.BitVec (Atom)

def move : Prim Bulk.Mask.all := ⟨.memmove, rfl⟩

def regs (n : BitVec 64) : Env Atom
  | 0 => .atom ⟨word, 1⟩
  | 1 => .atom ⟨word, 0⟩
  | _ => .atom ⟨word, n⟩

def policy (n : BitVec 64) := Bulk.SC.privateRegion 0 (1+n.toNat) (fun _ => true)

def port (n : BitVec 64) := Bulk.SC.port (fun (_ : Unit) _ => policy n)

def call (n : BitVec 64) : Bulk.Call := ⟨1, .memmove 0, n.toNat⟩

def input (old : Nat → BitVec 8) : Silmaril.X86.MemoryModel.Tso.Mem := fun x => some (old x)

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Shift
