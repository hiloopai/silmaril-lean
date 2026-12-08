module

public import Silmaril.Machine.BNIL.Thms
import Silmaril.Machine.BNIL.Sail
import Silmaril.Machine.BNIL.VeIR
-- Load the interpreter and emitter implementations for `lean --run`.
meta import Silmaril.Machine.BNIL.Sail
meta import Silmaril.Machine.BNIL.VeIR

open Silmaril.Machine.BNIL

namespace ByteDemo

@[expose] public section

def address : UInt64 := 0x1000
def layout : MemoryLayout := ⟨[⟨address, 1⟩]⟩

/-- One BNIL block. Only the number of identical stores changes. -/
def program (writes : Nat) (b : UInt8) : Program :=
  let addr := Expr.literal 64 address
  let write := Stmt.store 1 .little addr (.literal 8 b.toUInt64)
  let body := List.replicate writes write ++ [.load 0 1 .little addr]
  let block : Block := { label := 0, body, term := .ret (.var 8 0) }
  ⟨#[{ params := [], locals := 1, blocks := #[block] }]⟩

structure Observation where
  answer : UInt64
  stored : Option UInt8
  events : Array MemEvent
  deriving BEq

def observe (writes : Nat) (b : UInt8) : Except String Observation := do
  -- Four steps cover two stores, the load and the return. Each run starts fresh.
  let (answer, s) ← run (program writes b) layout 0 0 [] {} 4
  return ⟨answer, s.memory[address]?, s.trace⟩

def expected (b : UInt8) (ops : List MemOp) : Observation :=
  ⟨b.toUInt64, some b, (ops.map fun op => ⟨0, op, address, 1, b.toUInt64⟩).toArray⟩

def unwritten := s!"uninitialized byte at {address}"

/-- Every byte gives the same return and snapshot in the two successful runs.
    Their full traces differ by one store. Deleting both stores changes the outcome. -/
theorem oneMoreWrite (b : UInt8) :
    observe 2 b = .ok (expected b [.store, .store, .load]) ∧
    observe 1 b = .ok (expected b [.store, .load]) ∧
    observe 0 b = .error unwritten := by
  have byteMask : mask 8 b.toUInt64 = b.toUInt64 :=
    congrArg UInt8.toUInt64 (UInt8.and_neg_one (a := b))
  have addrMask : mask 64 address = address := rfl
  have valid : layout.valid = true := rfl
  have inBounds : checkAccess layout address 1 = pure () := rfl
  have readBack (m : Memory) :
      loadBytes (storeBytes m address 1 .little b.toUInt64) address 1 .little =
      pure b.toUInt64 := load_store_byte m address b .little
  have snapshot (m : Memory) :
      (storeBytes m address 1 .little b.toUInt64)[address]? = some b := by
    simp [storeBytes, byteAt_single]
  have fresh : loadBytes ∅ address 1 .little = .error unwritten := by
    simp [loadBytes]
    rfl
  -- Unroll the interpreter, using the same read-back fact after either last store.
  simp [observe, run, entry, program, phiValues, eval,
    byteMask, addrMask, valid, inBounds, readBack, snapshot, fresh,
    List.range', Array.find?, List.forIn_cons, List.replicate_succ]
  exact ⟨rfl, rfl, rfl⟩

#print axioms oneMoreWrite

end

private def hex (x : UInt64) := "0x" ++ String.ofList (Nat.toDigits 16 x.toNat)

private def row (n : Nat) (b : UInt8) (ops : List MemOp) : IO Unit := do
  let actual ← IO.ofExcept (observe n b)
  unless actual == expected b ops do throw (IO.userError s!"unexpected observation for {n} stores")
  let some byte := actual.stored | throw (IO.userError "missing byte")
  let trace := String.intercalate " → " <| actual.events.toList.map fun e =>
    let op := if e.op == .store then "W" else "R"
    s!"{op}({hex e.value})"
  let aligned := String.ofList (trace.toList.leftpad 27 ' ')
  IO.println s!"   {n}        {actual.answer}       {hex byte.toUInt64}      {aligned}"

private def demo : IO Unit := do
  let b : UInt8 := 0x81
  let out : System.FilePath := ".lake/build/byte-demo"
  IO.FS.createDirAll out
  let call : Invocation := { target := 0, args := [] }
  for n in [2, 1, 0] do
    let p := program n b
    IO.ofExcept p.validate
    let mlir ← IO.ofExcept (VeIR.emit p layout [call] 3)
    IO.FS.writeFile (out / s!"{n}.mlir") mlir
    IO.FS.writeFile (out / s!"{n}.sail") (Sail.emit p layout [[call]])

  IO.println "\nSQLite encodes 128 as 81 00 (hex). The first byte, 0x81, is 129."
  IO.println "A separate BNIL experiment starts with one unwritten byte at 0x1000.\n"
  IO.println "writes    return    [0x1000]    ordered memory events"
  row 2 b [.store, .store, .load]
  row 1 b [.store, .load]
  let .error msg := observe 0 b | throw (IO.userError "unwritten read succeeded")
  unless msg == unwritten do throw (IO.userError msg)
  IO.println s!"   0        trap — {msg} ({hex address})\n"
  IO.println "Lean proved that for every byte the two successful runs agree on the"
  IO.println "return and final byte. Their traces differ by one write.\n"
  IO.println "Lean emitted Sail and VeIR source. Neither target ran."
  IO.println s!"  tools/bnil-varint/{out}/"

end ByteDemo

public def main : IO Unit := ByteDemo.demo
