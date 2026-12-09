module

public import Silmaril.Machine.BPF.Extended.Defs
public import Silmaril.Machine.BPF.Loops.Defs

/-! # A countdown and its full unrolling in eBPF

The input in R1 is a scalar. R0 accumulates the descending terms modulo 2⁶⁴.
See the [profile](../../../../docs/projects/bpf/LoopBridge.md).
-/

@[expose] public section

namespace Silmaril.Machine.BPF.LoopBridge

open ISA ISA.Extended
open Silmaril.Machine.BPF.Extended

variable {σ : Type}

def clear : Concrete := .core (.alu .w64 .mov 0 (.imm 0))
def addTerm : Concrete := .core (.alu .w64 .add 0 (.reg 1))
def decrement : Concrete := .core (.alu .w64 .sub 1 (.imm 1))

/-- JA at slot 4 returns to slot 1. The zero guard branches to EXIT at slot 5. -/
def countdown : List Concrete :=
  [clear, .core (.jump .w64 .eq 1 (.imm 0) 3), addTerm, decrement, .core (.ja (-4)), .core .exit]

def copies : Nat → List Concrete
  | 0 => [.core .exit]
  | n + 1 => addTerm :: decrement :: copies n

def unrolled (n : Nat) : List Concrete := clear :: copies n

/-- High-level finite sequence n, ..., 1. -/
def addIndex (k : Nat) (a : Word) : Loops.Control × Word :=
  (.more, a + BitVec.ofNat 64 (k + 1))

def sequence (n : Nat) : Loops.Run Word :=
  Loops.walk addIndex (List.range n).reverse 0 0

/-- At a loop header only the PC, accumulator and counter have changed. -/
def checkpoint (s : State σ) (pc : Int) (a k : Word) : State σ :=
  { s with pc, regs := (s.regs.put 1 k).put 0 a }

def execute (cfg : Config) (profile : Profile) (p : List Concrete)
    (d : Driver Imm KfuncId σ) (fuel : Nat) (s : State σ) : RunResult σ :=
  runBytes cfg profile .all (toBytes cfg.host p) d fuel s

/-! ## Helper 181 with a static callback and NULL context -/

/-- The wide first instruction binds slot 6 as the function address.
R1 already holds the count. The callback returns 1 precisely at index 2. -/
def helperProgram : List Concrete := [
  .core (.wide 2 (.codeAddr 5)), .core (.alu .w64 .mov 3 (.imm 0)),
  .core (.alu .w64 .mov 4 (.imm 0)), .helper 181, .core .exit,
  .core (.alu .w64 .mov 0 (.imm 1)), .core (.jump .w64 .eq 1 (.imm 2) 1),
  clear, .core .exit]

def callbackToken : Word := 0x1000

def helperConfig : Config :=
  { codeAddr := fun pc => if pc = 6 then some callbackToken else none }

/-- Single binding, NULL context, no memory effects. R5 is unused.
Count narrowing and signed return conversion happen at this boundary. -/
def loopOracle (f : Loops.Body UInt64 σ) : Oracle Imm KfuncId σ := fun req =>
  match req.target, req.args 0, req.args 1, req.args 2, req.args 3 with
  | .inl id, some n, some addr, some ctx, some flags =>
    if id = 181 ∧ addr = callbackToken ∧ ctx = 0 then
      let r := Loops.bpfLoop (UInt32.ofNat n.toNat) (UInt64.ofNat flags.toNat) f req.world.shared
      .returned (BitVec.ofInt 64 r.rc) { req.world with shared := r.state }
    else .fail (.rejected .external)
  | _, _, _, _, _ => .fail (.rejected .external)

def loopEnv (f : Loops.Body UInt64 σ) : Environment Imm KfuncId σ :=
  fun req reply => reply = loopOracle f req

def loopDriver (f : Loops.Body UInt64 σ) : Driver Imm KfuncId σ :=
  fun _ => loopOracle f

/-- A fresh callback frame. Only the index and NULL context are inputs. -/
def callbackStart (i : UInt64) : State Unit :=
  let s := initial { shared := () } i.toBitVec
  { s with pc := 6, regs := s.regs.put 2 0 }

def callbackRun (i : UInt64) : RunResult Unit :=
  run helperConfig helperProgram noCalls 4 (callbackStart i)

def stopAtTwo (i : UInt64) : Loops.Control :=
  if i.toBitVec = 2 then .stop else .more

/-- Record observed indices, newest first. The trace is instrumentation in
the environment. The VM callback itself is pure. -/
def vmCallback (i : UInt64) (log : List UInt64) : Loops.Control × List UInt64 :=
  (if (callbackRun i).reason? = some (.exit 1) then .stop else .more, i :: log)

/-- Closed-form observation for the index-2 callback at flags zero. -/
def callbackReply (n : UInt32) (log : List UInt64) : Loops.Reply (List UInt64) :=
  if n.toNat > Loops.maxLoops then ⟨-7, log⟩
  else
    let visits := min n.toNat 3
    ⟨visits, ([0, 1, 2].take visits).reverse ++ log⟩

/-- Expected state at EXIT after the helper's caller-saved register clobbers. -/
def helperEnd (s : State σ) (r : Loops.Reply σ) : State σ :=
  { s with pc := 5, regs := s.regs.returned (BitVec.ofInt 64 r.rc),
           world := { s.world with shared := r.state } }

end Silmaril.Machine.BPF.LoopBridge
