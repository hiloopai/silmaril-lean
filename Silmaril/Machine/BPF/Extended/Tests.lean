module

public import Silmaril.Machine.BPF.Extended.Thms

/-! Kernel-checked vectors. Numeric literals in bit-vector fields are wire bits. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Extended.Tests
open ISA ISA.Extended

def start : State Nat :=
  initial { packet := [0xaa, 0xbb, 0xcc, 0xdd], shared := 0 }

def test (is : List Core) (fuel : Nat) (cfg : Config := {}) : RunResult Nat :=
  run cfg (is.map (Insn.core : Core → Concrete)) noCalls fuel start

theorem arithmetic :
    alu .w64 .smod (-13) 3 = -1 ∧ alu .w32 .sdiv (-13) 3 = 0xfffffffc ∧
    alu .w32 .smod (-13) 0 = 0xfffffff3 ∧ alu .w64 .div 7 0 = 0 ∧
    alu .w64 .sdiv 0x8000000000000000 (-1) = 0x8000000000000000 ∧
    alu .w32 .smod 0x80000000 (-1) = 0 ∧ alu .w32 .mul 0x80000001 2 = 2 ∧
    alu .w32 .arsh 0x80000000 63 = 0xffffffff ∧ alu .w64 .lsh 3 65 = 6 := by
  decide +kernel

theorem conversions :
    movsx .w32 .b 0x80 = 0xffffff80 ∧ movsx .w64 .w 0xffffffff = -1 ∧
    swap .little .be .w64 0x0123456789abcdef = 0xefcdab8967452301 ∧
    swap .big .bswap .w16 0xabcde = 0xdebc ∧ swap .big .be .w16 0xabcde = 0xbcde := by
  decide +kernel

def loop : List Core := [
  .alu .w32 .mov 0 (.imm 2), .alu .w32 .sub 0 (.imm 1),
  .jump .w32 .ne 0 (.imm 0) (-2), .exit]

theorem loop_boundary :
    (test loop 5).reason? = none ∧ (test loop 5).state.pc = 3 ∧
    (test loop 6).reason? = some (.exit 0) := by decide +kernel

def jumps : List Core := [
  .alu .w64 .mov 0 (.imm (-1)), .jump .w64 .slt 0 (.imm 0) 2,
  .wide 0 (.literal 0), .jump .w32 .gt 0 (.imm 0) 1, .neg .w32 0, .exit]

theorem signed_and_unsigned :
    (test jumps 4).reason? = some (.exit (-1)) := by decide +kernel

theorem bad_targets :
    (test [.ja32 1, .wide 0 (.literal 1)] 2).reason? = some (.fault (.ub .badPC)) ∧
    (test [.ja (-2)] 2).reason? = some (.fault (.ub .badPC)) := by decide +kernel

theorem bad_inputs :
    (test [.alu .w64 .mov 10 (.imm 0)] 1).reason? = some (.fault (.rejected (.register 10))) ∧
    (test [.movsx .w32 .w 0 1] 1).reason? = some (.fault (.rejected .movsxWidth)) ∧
    (test [.exit] 1).reason? = some (.fault (.ub (.uninitializedReg 0))) := by decide +kernel

/-- The callee writes through a pointer to the caller's frame and uses its
own frame at the same offset. R6 is restored and the callee slot unmapped. -/
def calls : List Core := [
  .alu .w64 .mov 6 (.imm 30), .alu .w64 .mov 1 (.reg 10), .localCall 4,
  .load .w 2 10 (-4), .alu .w64 .add 0 (.reg 2), .alu .w64 .add 0 (.reg 6), .exit,
  .alu .w64 .mov 6 (.imm 99), .store .w 1 (-4) (.imm 5),
  .store .w 10 (-4) (.imm 7), .load .w 0 10 (-4), .exit]

theorem frame_return :
    (test calls 12).reason? = some (.exit 42) ∧
    (test calls 12).state.world.memory (frameBase 1 + 508) = .unmapped := by decide +kernel

theorem depth_limit :
    (test [.localCall (-1)] 8).reason? = some (.fault (.ub .callDepth)) := by decide +kernel

def signedLoad : List Core := [
  .store .w 10 (-4) (.imm 0x8012347f), .loadSigned .b 0 10 (-4), .exit]

theorem host_memory :
    (test signedLoad 3).reason? = some (.exit 127) ∧
    (test signedLoad 3 { host := .big }).reason? = some (.exit (-128)) := by decide +kernel

theorem memory_faults :
    (test [.load .h 0 10 (-2)] 1).reason? = some (.fault (.ub .unreadable)) ∧
    (test [.store .w 10 (-3) (.imm 1)] 1).reason? = some (.fault (.ub .unwritable)) ∧
    (test [.store .w 10 (-3) (.imm 1)] 1).state.world.memory (frameBase 0 + 509) = .uninit ∧
    (test [.atomic .w32 (.add false) 10 1 (-5)] 1).reason? = some (.fault (.ub .misaligned)) := by decide +kernel

theorem span_overflow : checkSpan false .h (-1) = .error (.ub .addressOverflow) := rfl

def cmpx (expected : Word) : RunResult Nat :=
  test [.store .w 10 (-4) (.imm (-1)), .wide 0 (.literal expected),
    .alu .w32 .mov 1 (.imm 7), .atomic .w32 .cmpxchg 10 1 (-4),
    .load .w 2 10 (-4), .exit] 6

theorem compare_exchange :
    (cmpx (-1)).reason? = some (.exit 0xffffffff) ∧
    (cmpx (-1)).state.regs 1 = some 7 ∧ (cmpx (-1)).state.regs 2 = some 7 ∧
    (cmpx 0).reason? = some (.exit 0xffffffff) ∧
    (cmpx 0).state.regs 2 = some 0xffffffff := by decide +kernel

def rmw : List Core := [
  .store .dw 10 (-8) (.imm (-1)), .alu .w32 .mov 1 (.imm 2),
  .atomic .w64 (.add true) 10 1 (-8), .atomic .w64 .xchg 10 1 (-8),
  .atomic .w64 (.xor false) 10 1 (-8), .load .dw 0 10 (-8), .exit]

theorem atomic_fetch :
    (test rmw 7).reason? = some (.exit (-2)) ∧
    (test rmw 7).state.regs 1 = some 1 := by decide +kernel

def relocations : Config where
  mapFd fd := if fd = 7 then some 100 else none
  mapIdx idx := if idx = 2 then some 100 else none
  mapValue m := if m = 100 then some 200 else none
  variableAddr id := some (id.setWidth 64 + 300)
  codeAddr pc := some (.ofInt 64 (400 + 8 * pc))

theorem wide_bindings :
    resolve relocations 0 (.mapFd 7) = some 100 ∧
    resolve relocations 0 (.mapIdx 2) = some 100 ∧
    resolve relocations 0 (.mapValue 7 (-4)) = some 196 ∧
    resolve relocations 0 (.mapIdxValue 2 1) = some 201 ∧
    resolve relocations 0 (.variableAddr 5) = some 305 ∧
    resolve relocations 4 (.codeAddr (-3)) = some 416 ∧
    (test [.wide 0 (.mapFd 8)] 1 relocations).reason? =
      some (.fault (.rejected .relocation)) := by decide +kernel

theorem packet_reads :
    (test [.loadAbs .w 0, .exit] 2).reason? = some (.exit 0xaabbccdd) ∧
    (test [.alu .w64 .mov 2 (.imm 2), .loadInd .h 2 (-1), .exit] 3).reason? =
      some (.exit 0xbbcc) ∧
    (test [.loadAbs .h 3] 1).reason? = some (.exit 0) ∧
    (test [.loadAbs .b 0] 1).state.regs 1 = none := by decide +kernel

/-- A toy environment. The helper writes a shared counter, a memory byte
and a packet. The kfunc sees the updated counter and an explicit argument. -/
def effects (choice : Bool) : Oracle Imm KfuncId Nat := fun req =>
  match req.target with
  | .inl id =>
    if id = 11 then
      let n := if choice then 20 else 10
      .returned 2 { shared := n, packet := [5],
                    memory := req.world.memory.replace 0 1 (fun _ => .ro 3) }
    else .fail (.rejected .external)
  | .inr id =>
    if id = ⟨11, 0⟩ then
      match req.args 0 with
      | some x => .returned (x + .ofNat 64 req.world.shared) req.world
      | none => .fail (.ub .external)
    else .fail (.rejected .external)

def alternatives : Environment Imm KfuncId Nat :=
  fun req reply => ∃ b, reply = effects b req

def external : List Concrete := [
  .helper 11, .core (.alu .w64 .mov 1 (.reg 0)), .kfunc ⟨11, 0⟩,
  .core (.alu .w64 .mov 6 (.reg 0)), .core (.loadAbs .b 0),
  .core (.alu .w64 .add 6 (.reg 0)), .core (.alu .w32 .mov 1 (.imm 0)),
  .core (.load .b 0 1 0), .core (.alu .w64 .add 0 (.reg 6)), .core .exit]

def result (b : Bool) := run {} external (fun _ => effects b) 10 start

theorem external_allowed (b : Bool) : Run {} external alternatives 10 start (result b) :=
  run_sound _ (follows_of_allowed _ (fun _ _ => ⟨b, rfl⟩))

theorem external_outcomes :
    (result false).reason? = some (.exit 20) ∧ (result false).state.world.shared = 10 ∧
    (result true).reason? = some (.exit 30) ∧ (result true).state.world.shared = 20 := by
  decide +kernel

/-- Handwritten streams. Load 0x100000002 in R3, copy to R0, exit. -/
def little : List Byte := [
  0x18, 0x03, 0, 0, 2, 0, 0, 0,  0, 0, 0, 0, 1, 0, 0, 0,
  0xbf, 0x30, 0, 0, 0, 0, 0, 0,  0x95, 0, 0, 0, 0, 0, 0, 0]

def big : List Byte := [
  0x18, 0x30, 0, 0, 0, 0, 0, 2,  0, 0, 0, 0, 0, 0, 0, 1,
  0xbf, 0x03, 0, 0, 0, 0, 0, 0,  0x95, 0, 0, 0, 0, 0, 0, 0]

theorem byte_order :
    (runBytes {} .rfc9669 .disabled little noCalls 3 start).reason? =
      some (.exit 0x100000002) ∧
    (runBytes { host := .big } .rfc9669 .disabled big noCalls 3 start).reason? =
      some (.exit 0x100000002) := by decide +kernel

theorem malformed :
    (runBytes {} .rfc9669 .all (little.take 8) noCalls 0 start).reason? =
      some (.fault (.rejected .encoding)) ∧
    (runBytes {} .rfc9669 .all (little ++ [0]) noCalls 3 start).reason? =
      some (.fault (.rejected .encoding)) ∧
    (runBytes {} .rfc9669 .disabled (little ++ [0x85,0,0,0,1,0,0,0]) noCalls 3 start).reason? =
      some (.fault (.rejected .encoding)) := by decide +kernel

def moduleCall : List Byte := [0x85,0x20,2,0,11,0,0,0, 0x95,0,0,0,0,0,0,0]

def moduleDriver : Driver Imm KfuncId Nat := fun _ req =>
  match req.target with
  | .inr id => .returned (id.btfId.setWidth 64 + id.moduleIndex.setWidth 64) req.world
  | .inl _ => .fail (.rejected .external)

theorem module_profiles :
    (runBytes {} .linux618 .all moduleCall moduleDriver 2 start).reason? = some (.exit 13) ∧
    (runBytes {} .rfc9669 .all moduleCall moduleDriver 2 start).reason? =
      some (.fault (.rejected .encoding)) := by decide +kernel

end Silmaril.Machine.BPF.Extended.Tests
