module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Spec
public import Silmaril.Wasm.Execution.ForthEngine.Words.Defs

/-! # A closed Wasm module exporting two stateful dictionary words -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device

inductive Word where
  | fetch | store
  deriving DecidableEq, Repr

def words : List Word := [.fetch, .store]

def Word.index : Word → Nat
  | .fetch => 0
  | .store => 1

def Word.descriptor : Word → Words.Descriptor
  | .fetch => ⟨"@", "device", "fetch", ⟨1, 1⟩⟩
  | .store => ⟨"!", "device", "store", ⟨2, 0⟩⟩

def Word.signature (w : Word) : Words.Signature := w.descriptor.sig

def table : Words.Table := words.map Word.descriptor

def Call.word : Call → Word
  | .fetch _ => .fetch
  | .store _ _ => .store

def Call.args : Call → List Cell
  | .fetch i => [i]
  | .store v i => [v, i]

/-- Trap on the unsigned index before forming a byte address. -/
def addressCode (n : Nat) (x : LocalIdx) : Expr :=
  [.localGet x, .intConst .i32 (BitVec.ofNat 32 n), .intRelOp .i32 (.lt .unsigned),
   .if_ .empty [] [.unreachable],
   .localGet x, .intConst .i32 4, .intBinOp .i32 .mul]

def Word.body (w : Word) (n : Nat) : Expr :=
  match w with
  | .fetch => addressCode n ⟨0⟩ ++ [.intLoad .i32 none ⟨0⟩ ⟨2, 0⟩]
  | .store => addressCode n ⟨1⟩ ++ [.localGet ⟨0⟩, .intStore .i32 none ⟨0⟩ ⟨2, 0⟩]

def Word.func (w : Word) (n : Nat) : Func :=
  ⟨Words.typeIdx w.index, [], w.body n⟩

def memory (n : Nat) : MemoryType :=
  ⟨.i32, ⟨Fin.ofNat _ (pages n), some (Fin.ofNat _ (pages n))⟩⟩

/-- Raw builder. The checked emitter accepts at most 2³⁰ cells. -/
def module (n : Nat) : Wasm.Module where
  types := Words.types table
  memories := [memory n]
  funcs := words.map (·.func n)
  exports := words.map (fun w => ⟨w.descriptor.exportName, .func (Words.idx w.index)⟩)

end Silmaril.Wasm.Execution.ForthEngine.Device
