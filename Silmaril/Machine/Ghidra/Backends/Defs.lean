module

public import Silmaril.Machine.Ghidra.Backends.CFG
public import Silmaril.Machine.Ghidra.Backends.Bounds.Defs
public import Silmaril.Machine.Ghidra.Backends.Scalar.Defs
public import Silmaril.Machine.Ghidra.Varint.Defs

/-! Checked CFG used by the SQLite length backends. Labels are byte offsets.
Each block contains the straight-line part of one IMARK and one explicit
terminator. The scalar semantics uses fixed-width words. -/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Backends

open Varint

inductive Action where
  | unary (op : Unary) (dst a : Varnode)
  | binary (op : Binary) (dst a b : Varnode)
  deriving Repr, DecidableEq

abbrev Graph := List (Block Action Varnode)

inductive Diagnostic where
  | empty
  | layout (expected pc size : Nat)
  | invalid (pc index : Nat) (reason : Fault)
  | edge (pc dst : Nat)
  deriving Repr, DecidableEq

/-- Reuse the operand and alias rules of the source. During static checking
only the presence and width of a cell matter, so writes record zero. -/
def Action.step (act : Action) (s : Scratch) (checking : Bool) : Except Fault Scratch := do
  match act with
  | .unary op dst a =>
    unless op.widths dst.size a.size do throw .badWidth
    let x ← s.read a
    s.write dst (if checking then 0 else Scalar.unary op a.size x)
  | .binary op dst a b =>
    unless op.widths dst.size a.size b.size do throw .badWidth
    let x ← s.read a
    let y ← s.read b
    s.write dst (if checking then 0 else Scalar.binary op a.size x y)

/-- A conditional branch must end its IMARK. Other control or memory
operations are rejected, including a suffix resembling a return. -/
def splitOps (pc next : Nat) : Nat → List Op →
    Except Diagnostic (List Action × Exit Varnode)
  | _, [] => .ok ([], .jump next)
  | k, .unary op d a :: rest =>
    (splitOps pc next (k + 1) rest).map fun (body, e) => (.unary op d a :: body, e)
  | k, .binary op d a b :: rest =>
    (splitOps pc next (k + 1) rest).map fun (body, e) => (.binary op d a b :: body, e)
  | _, [.CBRANCH target cond] => .ok ([], .branch cond target next)
  | k, _ => .error (.invalid pc k .unsupported)

def splitInstr (i : Instr) : Except Diagnostic (Block Action Varnode) :=
  match i.ops with
  | [.LOAD_RAM .RIP .RSP, .binary .INT_ADD .RSP .RSP (.k 8 8), .RETURN .RIP] =>
    .ok ⟨i.pc, [], .ret⟩
  | _ => (splitOps i.pc (i.pc + i.size) 0 i.ops).map fun (body, e) => ⟨i.pc, body, e⟩

/-- Check both edges, even when a condition is constant. Unique-space
definitions are local to this block, including in unreachable padding. -/
def checkBlock (labels : List Nat) (size : Nat) (b : Block Action Varnode) : Except Diagnostic Unit := do
  let edge := fun dst =>
    if labels.contains dst then Except.ok () else .error (.edge b.pc dst)
  let mut s : Scratch := ⟨{ rdi := 0 }, []⟩
  for (act, k) in b.body.zipIdx do
    s ← (act.step s true).mapError (.invalid b.pc k)
  match b.exit with
  | .ret => unless size == 1 do throw (.invalid b.pc 0 .unsupported)
  | .jump dst => edge dst
  | .branch cond yes no =>
    unless cond.size == 1 do throw (.invalid b.pc b.body.length .badWidth)
    let _ ← (s.read cond).mapError (.invalid b.pc b.body.length)
    edge yes
    edge no

def lowerFrom (labels : List Nat) : Nat → List Instr → Except Diagnostic Graph
  | _, [] => .ok []
  | addr, i :: rest => do
    unless i.pc == addr && i.size > 0 && i.size ≤ 15 do throw (.layout addr i.pc i.size)
    let b ← splitInstr i
    checkBlock labels i.size b
    let bs ← lowerFrom labels (addr + i.size) rest
    return b :: bs

/-- Accept a nonempty, contiguous partition starting at zero. -/
def lower (p : List Instr) : Except Diagnostic Graph :=
  if p.isEmpty then .error .empty else lowerFrom (p.map Instr.pc) 0 p

def runBody (e : Exit Varnode) : List Action → Scratch → Except Fault Flow
  | a :: rest, s => do runBody e rest (← a.step s false)
  | [], s =>
    match e with
    | .ret => .ok (.done s.regs)
    | .jump dst => .ok (.next dst s.regs)
    | .branch cond yes no => do
      unless cond.size == 1 do throw .badWidth
      let v ← s.read cond
      return .next (if v = 0 then no else yes) s.regs

def unpack : Flow → Option Nat × Regs
  | .done r => (none, r)
  | .next dst r => (some dst, r)

def sourceStep (p : List Instr) (pc : Nat) (r : Regs) : Except Fault (Option Nat × Regs) :=
  match p.find? (·.pc == pc) with
  | none => .error .badPC
  | some i => (i.step r).map unpack

def targetStep (g : Graph) (pc : Nat) (r : Regs) : Except Fault (Option Nat × Regs) :=
  match g.find? (·.pc == pc) with
  | none => .error .badPC
  | some b => (runBody b.exit b.body ⟨r, []⟩).map unpack

def source (p : List Instr) : Nat → Nat → Regs → Run Fault Regs :=
  walk (sourceStep p) .exhausted

def interpret (g : Graph) : Nat → Nat → Regs → Run Fault Regs :=
  walk (targetStep g) .exhausted

/-- The concrete checked graph. Constructing it requires successful lowering. -/
def lengthCFG : Graph := (lower code).toOption.get (by rfl)

/-- Observe EAX at return with the same opaque caller as `Varint.runLength`. -/
def length {σ : Type} (x : UInt64) (caller : σ) : Except Fault (UInt64 × σ) := do
  let r ← (interpret lengthCFG budget 0 { rdi := x.toNat }).result
  return ((r.rax % modulus 4).toUInt64, caller)

end Silmaril.Machine.Ghidra.Backends
