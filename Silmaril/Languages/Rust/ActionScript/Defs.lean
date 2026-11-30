module

public import Silmaril.SSA.RVSDG.ActionScript.Defs

/-!
# A checked-byte import fixture for the Rust semantics experiment

The fixture uses the domains of Rust's `u8::checked_add` by one and
`u8::checked_mul` by two. Its host converts an out-of-range result into an
overflow fault and counts successful calls in the explicit state port. These
are the fixture's chosen import semantics. Relating them to an external Rust
implementation requires a separate agreement result at the import boundary.
-/

@[expose] public section

namespace Silmaril.Languages.Rust.ActionScript

open Silmaril.SSA.RVSDG
open Silmaril.SSA.RVSDG.ActionScript (Script ports runGraph)

inductive Import where
  | addOne
  | double
  deriving BEq, Repr

abbrev ByteState := ports (V := Unit) () [()]

/-- Both imports consume and return a byte and a success counter. -/
inductive Opcode : Dialect Unit Unit where
  | call (name : Import) : Opcode ByteState ByteState

abbrev Program := Script Opcode () [()] [()]
abbrev Val := PortType.Val (fun _ : Unit => UInt8) (fun _ : Unit => Nat)

structure Overflow where
  importName : Import
  operand : UInt8
  deriving BEq, Repr

def input (count : Nat) (byte : UInt8) : Tuple Val ByteState :=
  .cons count (.cons byte .nil)

def step : {ins outs : Ports (PortType Unit Unit)} → Opcode ins outs → Tuple Val ins →
    Except Overflow (Tuple Val outs)
  | _, _, .call name, .cons count (.cons byte .nil) =>
    let result := match name with
      | .addOne => byte.toNat + 1
      | .double => byte.toNat * 2
    if result < 256 then .ok (input (Nat.succ count) (UInt8.ofNat result))
    else .error ⟨name, byte⟩

def run (program : Program) (count : Nat) (byte : UInt8) : Except Overflow (Tuple Val ByteState) :=
  runGraph step program.lower (input count byte)

end Silmaril.Languages.Rust.ActionScript
