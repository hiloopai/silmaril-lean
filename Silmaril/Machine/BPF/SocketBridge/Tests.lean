module

public import Silmaril.Machine.BPF.SocketBridge.Thms

/-! Independent classic and eBPF slots, and kernel-checked executions. -/

@[expose] public section
namespace Silmaril.Machine.BPF.SocketBridge.Tests
open Programs.SocketFilter (initial)

/-- Drop lengths below three, otherwise return the length. -/
def gate : List ISA.Classic.Insn :=
  [.loadLen .a, .jump .ge (.k 3) 1 0, .retK 0, .retA]

/-- Big-endian sock_filter records. -/
def classicBE : List ISA.Byte := [
  0, 0x80, 0, 0, 0, 0, 0, 0,
  0, 0x35, 1, 0, 0, 0, 0, 3,
  0, 0x06, 0, 0, 0, 0, 0, 0,
  0, 0x16, 0, 0, 0, 0, 0, 0]

/-- Little-endian bpf_insn slots. JGE32 skips the JA and the two-slot return of zero. -/
def socketLE : List ISA.Byte := [
  0x61, 0x11, 0, 0, 0, 0, 0, 0,
  0xbc, 0x19, 0, 0, 0, 0, 0, 0,
  0xb4, 0x00, 0, 0, 0, 0, 0, 0,
  0xb4, 0x07, 0, 0, 0, 0, 0, 0,
  0xbc, 0x90, 0, 0, 0, 0, 0, 0,
  0x36, 0x00, 3, 0, 3, 0, 0, 0,
  0x05, 0x00, 0, 0, 0, 0, 0, 0,
  0xb4, 0x00, 0, 0, 0, 0, 0, 0,
  0x95, 0x00, 0, 0, 0, 0, 0, 0,
  0x95, 0x00, 0, 0, 0, 0, 0, 0]

theorem fixture :
    ISA.Classic.fromBytes .big classicBE = some gate ∧
    compileBytes .big classicBE = some socketLE ∧
    Translation.compileBytes .big .little classicBE = some (socketLE.drop 8) := by decide +kernel

theorem gate_classic (e : Classic.Env) :
    Classic.eval gate.toArray e =
      .halt (.ret (if 3 ≤ (lengthWord e).toNat then (lengthWord e).toBitVec else 0)) := by
  by_cases h : 3 ≤ e.packet.size % 4294967296 <;>
    simp [lengthWord, h, gate, Classic.eval, Classic.run, Classic.step, Classic.execute,
      Classic.validOperands, Classic.writeResult, Classic.State.set, Classic.State.advance,
      Classic.State.source, Classic.test] <;> rfl

theorem gate_agrees (e : Classic.Env) (uid : UInt32) (fuel : Nat) (hf : 28 ≤ fuel) :
    Agrees gate socketLE e (initial (lengthWord e) uid) fuel := by
  have hc : compile gate = some (readLength :: Translation.emit gate) := by decide +kernel
  exact compile_correct_initial hc e uid fuel hf

def observe (bs : List ISA.Byte) (n : UInt32) (fuel : Nat := 28) :=
  (Host.runBytes Host.socketFilter bs fuel (initial n 11)).toOption.map
    fun r => (r.word, r.verdict, r.events)

theorem boundary :
    Classic.eval gate.toArray (Translation.flat #[1,2]) = .halt (.ret 0) ∧
    Classic.eval gate.toArray (Translation.flat #[1,2,3]) = .halt (.ret 3) ∧
    observe socketLE 2 = some (0, .drop, [.read 0 4 (.scalar 2)]) ∧
    observe socketLE 3 = some (3, .capture 3, [.read 0 4 (.scalar 3)]) ∧
    observe socketLE 0xffffffff =
      some (0xffffffff, .capture 0xffffffff, [.read 0 4 (.scalar 0xffffffff)]) := by decide +kernel

/-- Without the LDX the threshold sees the model address 0x10000 even on an empty packet. -/
theorem unadapted :
    Classic.eval gate.toArray (Translation.flat #[]) = .halt (.ret 0) ∧
    observe socketLE 0 = some (0, .drop, [.read 0 4 (.scalar 0)]) ∧
    observe (socketLE.drop 8) 0 = some (65536, .capture 65536, []) := by decide +kernel

/-- M[15] survives the register overwrite. DIV X takes the early exit when LEN is zero. -/
def divide : List ISA.Classic.Insn :=
  [.loadLen .a, .store .a 15, .loadImm .a 21, .loadMem .x 15, .alu .div .x, .retA]

def quotient (n : UInt32) :=
  (compile divide).bind fun q => observe (ISA.Extended.toBytes .little q) n (budget divide.length)

theorem scratch_and_drop :
    Classic.eval divide.toArray (Translation.flat #[]) = .halt (.drop .zeroDivisor) ∧
    quotient 0 = some (0, .drop, [.read 0 4 (.scalar 0)]) ∧
    quotient 3 = some (7, .capture 7, [.read 0 4 (.scalar 3)]) := by decide +kernel

theorem rejection :
    compile [.ja 1, .loadAbs .b 0, .retA] = none ∧
    compile [.loadInd .w 0, .retA] = none ∧
    compile [.loadMsh 0, .retA] = none ∧
    compile [.loadMem .a 15, .retA] = none ∧
    compileBytes .big (classicBE.drop 1) = none ∧
    compileBytes .little [0x06, 0, 1, 0, 0, 0, 0, 0] = none := by decide +kernel

def gateFailure (host : Programs.State UInt32) (fuel : Nat) : Option Host.Error :=
  match Host.runBytes Host.socketFilter socketLE fuel host with
  | .error e => some e
  | .ok _ => none

theorem host_checks :
    gateFailure (initial 3 11) 6 = some .fuel ∧
    gateFailure { host := 11, ctx := fun _ => none } 28 = some (.vm (.ub .unreadable)) ∧
    gateFailure { host := 11, ctx := (initial 3 11).ctx.put 0 (.scalar 0x100000000) } 28 =
      some .layout := by decide +kernel

end Silmaril.Machine.BPF.SocketBridge.Tests
