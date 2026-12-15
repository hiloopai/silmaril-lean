module
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.Defs
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Vex

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV
open Codec
namespace IRSB
abbrev E := Vex.Raw.Expr
abbrev S := Vex.Raw.Stmt
abbrev B := Vex.Raw.Block

inductive Cell where
  | slot (offset bytes : Nat)
  | literal (bytes value : Nat)
  deriving DecidableEq, Repr

def Cell.size : Cell → Nat
  | .slot _ n | .literal n _ => n

def cell : Varnode → Cell
  | .RAX => .slot 16 8
  | .EAX => .slot 16 4
  | .AL => .slot 16 1
  | .RCX => .slot 24 8
  | .ECX => .slot 24 4
  | .CL => .slot 24 1
  | .RDX => .slot 32 8
  | .EDX => .slot 32 4
  | .DL => .slot 32 1
  | .RSP => .slot 48 8
  | .RSI => .slot 64 8
  | .ESI => .slot 64 4
  | .SIL => .slot 64 1
  | .RDI => .slot 72 8
  | .R8 => .slot 80 8
  | .R8D => .slot 80 4
  | .R8B => .slot 80 1
  | .R9 => .slot 88 8
  | .R9D => .slot 88 4
  | .RIP => .slot 184 8
  | .CF => .slot 200 1
  | .OF => .slot 201 1
  | .SF => .slot 202 1
  | .ZF => .slot 203 1
  | .PF => .slot 204 1
  | .u i n => .slot (i+256) n
  | .k n x => .literal n x

def origin : Cell → Varnode
  | .literal n x => .k n x
  | .slot o n =>
    if o ≥ 256 then .u (o-256) n else
    match o,n with
    | 16,8 => .RAX
    | 16,4 => .EAX
    | 16,1 => .AL
    | 24,8 => .RCX
    | 24,4 => .ECX
    | 24,1 => .CL
    | 32,8 => .RDX
    | 32,4 => .EDX
    | 32,1 => .DL
    | 48,8 => .RSP
    | 64,8 => .RSI
    | 64,4 => .ESI
    | 64,1 => .SIL
    | 72,8 => .RDI
    | 80,8 => .R8
    | 80,4 => .R8D
    | 80,1 => .R8B
    | 88,8 => .R9
    | 88,4 => .R9D
    | 184,8 => .RIP
    | 200,1 => .CF
    | 201,1 => .OF
    | 202,1 => .SF
    | 203,1 => .ZF
    | 204,1 => .PF
    | _,_ => .RIP

def fetch (s : Scratch) : Cell → Except Fault Nat
  | .literal n x =>
    if n ∈ [1,4,8] && x < modulus n then .ok x else .error .badWidth
  | .slot o n =>
    if o ≥ 256 then do
      let some (_, w, x) := s.temps.find? (·.1 == o-256) | throw .undefinedTemp
      unless w == n do throw .badWidth
      return x
    else match o,n with
    | 16,8 => .ok s.regs.rax
    | 16,4 => .ok (s.regs.rax % modulus 4)
    | 16,1 => .ok (s.regs.rax % 256)
    | 24,8 => .ok s.regs.rcx
    | 24,4 => .ok (s.regs.rcx % modulus 4)
    | 24,1 => .ok (s.regs.rcx % 256)
    | 32,8 => .ok s.regs.rdx
    | 32,4 => .ok (s.regs.rdx % modulus 4)
    | 32,1 => .ok (s.regs.rdx % 256)
    | 48,8 => .ok s.regs.rsp
    | 64,8 => .ok s.regs.rsi
    | 64,4 => .ok (s.regs.rsi % modulus 4)
    | 64,1 => .ok (s.regs.rsi % 256)
    | 72,8 => .ok s.regs.rdi
    | 80,8 => .ok s.regs.r8
    | 80,4 => .ok (s.regs.r8 % modulus 4)
    | 80,1 => .ok (s.regs.r8 % 256)
    | 88,8 => .ok s.regs.r9
    | 88,4 => .ok (s.regs.r9 % modulus 4)
    | 200,1 => .ok s.regs.cf
    | 201,1 => .ok s.regs.of_
    | 202,1 => .ok s.regs.sf
    | 203,1 => .ok s.regs.zf
    | 204,1 => .ok s.regs.pf
    | _,_ => .error .unsupported

def assign (s : Scratch) (x : Nat) : Cell → Except Fault Scratch
  | .literal .. => .error .badOperand
  | .slot o n =>
    if o ≥ 256 then
      let i := o-256
      if i % 8 == 0 && n ∈ [1,4,8] then .ok { s with temps := (i,n,x)::s.temps }
      else .error .badWidth
    else match o,n with
    | 16,8 => .ok { s with regs.rax := x }
    | 16,4 => .ok { s with regs.rax := replaceLow32 s.regs.rax x }
    | 24,8 => .ok { s with regs.rcx := x }
    | 24,4 => .ok { s with regs.rcx := replaceLow32 s.regs.rcx x }
    | 32,8 => .ok { s with regs.rdx := x }
    | 32,4 => .ok { s with regs.rdx := replaceLow32 s.regs.rdx x }
    | 64,8 => .ok { s with regs.rsi := x }
    | 64,4 => .ok { s with regs.rsi := replaceLow32 s.regs.rsi x }
    | 72,8 => .ok { s with regs.rdi := x }
    | 80,8 => .ok { s with regs.r8 := x }
    | 80,4 => .ok { s with regs.r8 := replaceLow32 s.regs.r8 x }
    | 88,8 => .ok { s with regs.r9 := x }
    | 88,4 => .ok { s with regs.r9 := replaceLow32 s.regs.r9 x }
    | 200,1 => .ok { s with regs.cf := x }
    | 201,1 => .ok { s with regs.of_ := x }
    | 202,1 => .ok { s with regs.sf := x }
    | 203,1 => .ok { s with regs.zf := x }
    | 204,1 => .ok { s with regs.pf := x }
    | _,_ => .error .unsupported
