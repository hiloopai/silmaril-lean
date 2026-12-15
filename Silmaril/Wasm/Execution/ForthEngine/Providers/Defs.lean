module

public import Silmaril.Wasm.Execution.ForthEngine.Words.Defs
public import Silmaril.Wasm.Execution.Core.Runtime

/-! # Two dictionary modules for the variable-arity Forth ABI

The same import table selects signed or unsigned integer division at link time.
All operands and results are in declaration order, deepest cell first.
-/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Providers

inductive Word where
  | limit | assert | divmod | quot
  deriving DecidableEq, Repr

def words : List Word := [.limit, .assert, .divmod, .quot]

def Word.index : Word → Nat
  | .limit => 0
  | .assert => 1
  | .divmod => 2
  | .quot => 3

def Word.descriptor : Word → Words.Descriptor
  | .limit => ⟨"word-max", "dict", "limit", ⟨0, 1⟩⟩
  | .assert => ⟨"assert", "dict", "assert", ⟨1, 0⟩⟩
  | .divmod => ⟨"/mod", "dict", "divmod", ⟨2, 2⟩⟩
  | .quot => ⟨"quot", "dict", "quot", ⟨2, 1⟩⟩

def Word.signature (w : Word) : Words.Signature := w.descriptor.sig

def table : Words.Table := words.map Word.descriptor

def maximum : Signedness → BitVec 32
  | .signed => 0x7fffffff
  | .unsigned => 0xffffffff

/-- Return (remainder, quotient). Signed division truncates toward zero.
The signed minimum divided by minus one has no representable quotient. -/
def divide (sx : Signedness) (x y : BitVec 32) : Option (BitVec 32 × BitVec 32) :=
  if y = 0 then none else
  match sx with
  | .unsigned => some (x % y, x / y)
  | .signed =>
    if x = BitVec.intMin 32 ∧ y = -1 then none else some (x.srem y, x.sdiv y)

/-- `none` rejects an incorrect argument count before invocation.
A reached assertion failure or division fault is a Wasm trap. -/
def Word.spec? (w : Word) (sx : Signedness) (xs : List (BitVec 32)) : Option Core.Result :=
  match w, xs with
  | .limit, [] => some (.values [.i32 (maximum sx)])
  | .assert, [x] => some (if x = 0 then .trap else .values [])
  | .divmod, [x, y] => some (match divide sx x y with
      | none => .trap
      | some (r, q) => .values [.i32 r, .i32 q])
  | .quot, [x, y] => some (match divide sx x y with
      | none => .trap
      | some (_, q) => .values [.i32 q])
  | _, _ => none

def binary (op : IntBinOp) : Expr :=
  [.localGet ⟨0⟩, .localGet ⟨1⟩, .intBinOp .i32 op]

def Word.body (w : Word) (sx : Signedness) : Expr :=
  match w with
  | .limit => [.intConst .i32 (maximum sx)]
  | .assert => [.localGet ⟨0⟩, .if_ .empty [] [.unreachable]]
  | .divmod => binary (.rem sx) ++ binary (.div sx)
  | .quot => binary (.div sx)

def Word.func (w : Word) (sx : Signedness) : Func :=
  ⟨Words.typeIdx w.index, [], w.body sx⟩

def module (sx : Signedness) : Wasm.Module where
  types := Words.types table
  funcs := words.map (·.func sx)
  exports := words.map (fun w => ⟨w.descriptor.exportName, .func (Words.idx w.index)⟩)

end Silmaril.Wasm.Execution.ForthEngine.Providers
