module

public import Silmaril.Machine.BPF.LoopBridge.Thms

/-! # Literal eBPF records and kernel-checked execution traces -/

@[expose] public section

namespace Silmaril.Machine.BPF.LoopBridge.Tests

open ISA ISA.Extended
open Silmaril.Machine.BPF.Extended

def loopLE : List Byte := [
  0xb7, 0, 0, 0, 0, 0, 0, 0,
  0x15, 1, 3, 0, 0, 0, 0, 0,
  0x0f, 0x10, 0, 0, 0, 0, 0, 0,
  0x17, 1, 0, 0, 1, 0, 0, 0,
  0x05, 0, 0xfc, 0xff, 0, 0, 0, 0,
  0x95, 0, 0, 0, 0, 0, 0, 0]

def loopBE : List Byte := [
  0xb7, 0, 0, 0, 0, 0, 0, 0,
  0x15, 0x10, 0, 3, 0, 0, 0, 0,
  0x0f, 1, 0, 0, 0, 0, 0, 0,
  0x17, 0x10, 0, 0, 0, 0, 0, 1,
  0x05, 0, 0xff, 0xfc, 0, 0, 0, 0,
  0x95, 0, 0, 0, 0, 0, 0, 0]

theorem countdown_wire :
    toBytes .little countdown = loopLE ∧ toBytes .big countdown = loopBE := by decide +kernel

def probe (bs : List Byte) (host : Endian) (n : Word) (fuel : Nat) : RunResult Unit :=
  runBytes { host } .rfc9669 .all bs noCalls fuel (initial { shared := () } n)

theorem zero_trip : (probe loopLE .little 0 3).reason? = some (.exit 0) := by decide +kernel

theorem big_endian : (probe loopBE .big 4 19).reason? = some (.exit 10) := by decide +kernel

/-- Suspended or stopped PC and both registers at each instruction budget. -/
def trace (bs : List Byte) (n : Word) (fuel : Nat) : List (Int × Option Word × Option Word) :=
  (List.range (fuel + 1)).map fun k =>
    let s := (probe bs .little n k).state
    (s.pc, s.regs 0, s.regs 1)

theorem countdown_trace :
    trace loopLE 2 11 = [
      (0, none, some 2), (1, some 0, some 2), (2, some 0, some 2),
      (3, some 2, some 2), (4, some 2, some 1), (1, some 2, some 1),
      (2, some 2, some 1), (3, some 3, some 1), (4, some 3, some 0),
      (1, some 3, some 0), (5, some 3, some 0), (5, some 3, some 0)] := by decide +kernel

theorem unrolled_trace :
    trace (toBytes .little (unrolled 2)) 2 6 = [
      (0, none, some 2), (1, some 0, some 2), (2, some 2, some 2),
      (3, some 2, some 1), (4, some 3, some 1), (5, some 3, some 0),
      (5, some 3, some 0)] := by decide +kernel

theorem exit_budget :
    (probe loopLE .little 2 10).reason? = none ∧
    (probe loopLE .little 2 11).reason? = some (.exit 3) ∧
    (probe (toBytes .little (unrolled 2)) .little 2 6).reason? = some (.exit 3) :=
  by decide +kernel

theorem modular_sum :
    (probe loopLE .little (-1) 7).state.regs 0 = some (-3) := by decide +kernel

def helperLE : List Byte := [
  0x18, 0x42, 0, 0, 5, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0xb7, 3, 0, 0, 0, 0, 0, 0,
  0xb7, 4, 0, 0, 0, 0, 0, 0,
  0x85, 0, 0, 0, 181, 0, 0, 0,
  0x95, 0, 0, 0, 0, 0, 0, 0,
  0xb7, 0, 0, 0, 1, 0, 0, 0,
  0x15, 1, 1, 0, 2, 0, 0, 0,
  0xb7, 0, 0, 0, 0, 0, 0, 0,
  0x95, 0, 0, 0, 0, 0, 0, 0]

theorem helper_wire : toBytes .little helperProgram = helperLE := by decide +kernel

def invoke (n : Word) : RunResult (List UInt64) :=
  runBytes helperConfig .linux618 .all helperLE (loopDriver vmCallback) 5
    (initial { shared := [] } n)

theorem callback_break :
    let r := invoke 7
    r.reason? = some (.exit 3) ∧ r.state.world.shared.reverse = [0, 1, 2] ∧
      r.state.regs 1 = none ∧ r.state.regs 2 = none ∧ r.state.regs 10 = some (framePointer 0) :=
  by decide +kernel

theorem count_narrowing :
    let r := invoke 0x100000002
    r.reason? = some (.exit 2) ∧ r.state.world.shared.reverse = [0, 1] := by decide +kernel

theorem helper_error :
    let r := invoke 8388609
    r.reason? = some (.exit (-7)) ∧ r.state.world.shared = [] := by decide +kernel

/-- Start at CALL with two invalid arguments to check errno precedence. -/
theorem flags_first :
    let s : State (List UInt64) := initial { shared := [9] } 8388609
    let args := ((s.regs.put 2 callbackToken).put 3 0).put 4 0x100000000
    let r := runBytes helperConfig .linux618 .all helperLE (loopDriver vmCallback) 2
      { s with pc := 4, regs := args }
    r.reason? = some (.exit (-22)) ∧ r.state.world.shared = [9] := by decide +kernel

end Silmaril.Machine.BPF.LoopBridge.Tests
