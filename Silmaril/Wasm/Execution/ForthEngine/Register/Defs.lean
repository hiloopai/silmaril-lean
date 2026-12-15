module

public import Silmaril.Wasm.Modules

/-! # Forth provider registration in a private Wasm function table -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register

/-- The engine has no imported tables. Table zero must remain private. -/
def table (n : Nat) : Wasm.Table :=
  let size := Fin.ofNat (2 ^ 64) n
  ⟨⟨.i32, ⟨size, some size⟩, ⟨true, .abstract .func⟩⟩, [.refNull (.abstract .func)]⟩

def provider (i : Nat) : FuncIdx := ⟨Fin.ofNat _ i⟩

/-- Make each imported function a declared reference target. This
declarative segment does not install the providers at instantiation. -/
def declarations (n : Nat) : Elem :=
  ⟨⟨true, .abstract .func⟩, (List.range n).map (fun i => [.refFunc (provider i)]), .declarative⟩

def bindSlot (i : Nat) : Expr :=
  [.intConst .i32 (BitVec.ofNat 32 i), .refFunc (provider i), .tableSet ⟨0⟩]

/-- `ty` is the shared () → i32 type. Imports come first in slot order.
Re-running this function writes the same references and returns zero. -/
def «initialize» (n : Nat) (ty : TypeIdx) : Func :=
  ⟨ty, [], (List.range n).flatMap bindSlot ++ [.intConst .i32 0]⟩

/-- For an in-range slot, leave a boolean on the operand stack. The
builtin dispatcher can return unavailable before any writes. -/
def missing (i : Nat) : Expr :=
  [.intConst .i32 (BitVec.ofNat 32 i), .tableGet ⟨0⟩, .refIsNull]

/-- Arguments have already been pushed in Wasm order. The call checks
the reference against the expected function type. -/
def callCode (i : Nat) (ty : TypeIdx) : Expr :=
  [.intConst .i32 (BitVec.ofNat 32 i), .callIndirect ⟨0⟩ ty]

end Silmaril.Wasm.Execution.ForthEngine.Register
