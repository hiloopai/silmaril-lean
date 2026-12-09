module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Limits.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Instr.Defs

@[expose] public section

/-! # Wax full target validation: atomic operations (threads)

The static rules of one atomic memory access, from `check_atomic_memarg` and
`Atomics.signature`/`access_bytes` (`src/lib-wasm/validation.ml`, `src/lib-wasm/atomics.ml`
of ocsigen/wax `v0.3.0`, commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`):

* `AtomicExists`: the operation is a real instruction. A narrow access is strictly
  narrower than its value type, so `i32.atomic.load32_u` does not exist. Upstream leaves
  this to its encoder; here it is a validity rule, and `Thms` proves it agrees with the
  threads opcode table of `Target.Atomics`.
* `AtomicMemArgOk`: the alignment is **exactly** the access width (not merely at most, as
  for plain loads), and the offset fits the memory's address type.
* `atomicOperands`/`atomicResults`: the stack signature after the address operand.

Atomic accesses are valid on unshared memories too, as in the threads proposal and upstream.
`memory.atomic.wait*` traps at run time on an unshared memory, but that is not a validation
error.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

def narrowBytes : NarrowWidth → Nat
  | .w8 => 1 | .w16 => 2 | .w32 => 4

def intBytes : IntKind → Nat
  | .i32 => 4 | .i64 => 8

def intVal : IntKind → BValType
  | .i32 => .i32 | .i64 => .i64

/-- The value type of an address. -/
def addrVal : AddressType → BValType
  | .i32 => .i32 | .i64 => .i64

/-- The access width of an operand of type `t`, narrowed to `w`. -/
def accessWidth (t : IntKind) (w : Option NarrowWidth) : Nat :=
  match w with
  | some w => narrowBytes w
  | none => intBytes t

/-- `access_bytes`: the bytes an atomic operation accesses, which is also its required
alignment. -/
def atomicAccessBytes : AtomicOp → Nat
  | .notify => 4
  | .wait t => intBytes t
  | .load t w | .store t w | .rmw _ t w => accessWidth t w

/-- A narrow width is strictly narrower than the value type. -/
def NarrowOk (t : IntKind) : Option NarrowWidth → Prop
  | none => True
  | some w => narrowBytes w < intBytes t

instance (t : IntKind) (w : Option NarrowWidth) : Decidable (NarrowOk t w) := by
  cases w <;> unfold NarrowOk <;> infer_instance

/-- The operation exists. -/
def AtomicExists : AtomicOp → Prop
  | .notify | .wait _ => True
  | .load t w | .store t w | .rmw _ t w => NarrowOk t w

instance (op : AtomicOp) : Decidable (AtomicExists op) := by
  cases op <;> unfold AtomicExists <;> infer_instance

/-- `Atomics.signature`: operands after the address, bottom first. -/
def atomicOperands : AtomicOp → List BValType
  | .notify => [.i32]
  | .wait t => [intVal t, .i64]
  | .load _ _ => []
  | .store t _ => [intVal t]
  | .rmw .cmpxchg t _ => [intVal t, intVal t]
  | .rmw _ t _ => [intVal t]

/-- `Atomics.signature`: results. -/
def atomicResults : AtomicOp → List BValType
  | .notify | .wait _ => [.i32]
  | .load t _ | .rmw _ t _ => [intVal t]
  | .store _ _ => []

/-- The memory argument of an atomic access to a memory with address type `a`. -/
structure AtomicMemArgOk (a : AddressType) (op : AtomicOp) (m : MemArg) : Prop where
  align : m.align = atomicAccessBytes op
  offset : m.offset < 2 ^ addrBits a

instance (a : AddressType) (op : AtomicOp) (m : MemArg) : Decidable (AtomicMemArgOk a op m) :=
  decidable_of_iff (m.align = atomicAccessBytes op ∧ m.offset < 2 ^ addrBits a)
    ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩⟩

end Silmaril.Wasm.Wax.Full.Validate
