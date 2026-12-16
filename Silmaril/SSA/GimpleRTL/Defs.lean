module

public import Silmaril.SSA.Selection.Defs

/-! GIMPLE assignments after SSA destruction and GCC-style RTL sets.
Source variables are unsigned 32-bit scalars. Each maps to a distinct
SImode pseudo-register on the abstract target. -/

@[expose] public section
namespace Silmaril.SSA.GimpleRTL
open Selection
open Lean (ToJson FromJson)

inductive Operand where
  | reg (id : Nat)
  | imm (value : Literal)
  deriving Repr, DecidableEq, ToJson, FromJson

def Operand.read (s : Regs) : Operand → Word
  | .reg r => s r
  | .imm k => k.bits

def Operand.reads : Operand → List Nat
  | .reg r => [r]
  | .imm _ => []

/-- One GIMPLE_ASSIGN, with atomic operands and a scalar destination. -/
inductive Assign where
  | copy (dst : Nat) (src : Operand)
  | plus (dst : Nat) (x y : Operand)
  | mult (dst : Nat) (x y : Operand)
  deriving Repr, DecidableEq, ToJson, FromJson

def Assign.dst : Assign → Nat
  | .copy r _ | .plus r _ _ | .mult r _ _ => r

def Assign.reads : Assign → List Nat
  | .copy _ x => x.reads
  | .plus _ x y | .mult _ x y => x.reads ++ y.reads

def Assign.step (s : Regs) : Assign → Regs
  | .copy d x => write s d (x.read s)
  | .plus d x y => write s d (x.read s + y.read s)
  | .mult d x y => write s d (x.read s * y.read s)

/-- Right-hand side of a whole-register SET. The shift count is fixed at one. -/
inductive Rtx where
  | atom (src : Operand)
  | plusSI (x y : Operand)
  | multSI (x y : Operand)
  | ashift1SI (x : Operand)
  deriving Repr, DecidableEq, ToJson, FromJson

def Rtx.reads : Rtx → List Nat
  | .atom x | .ashift1SI x => x.reads
  | .plusSI x y | .multSI x y => x.reads ++ y.reads

def Rtx.eval (s : Regs) : Rtx → Word
  | .atom x => x.read s
  | .plusSI x y => x.read s + y.read s
  | .multSI x y => x.read s * y.read s
  | .ashift1SI x => x.read s <<< 1

/-- A single RTL effect. All reads precede the write, including aliases. -/
structure SetSI where
  dst : Nat
  rhs : Rtx
  deriving Repr, DecidableEq, ToJson, FromJson

def SetSI.step (s : Regs) (insn : SetSI) : Regs :=
  write s insn.dst (insn.rhs.eval s)

/-- Match multiplication by a right-hand literal two. Other multiplications
use the abstract target's SImode multiply pattern. -/
def Assign.expand : Assign → SetSI
  | .copy d x => ⟨d, .atom x⟩
  | .plus d x y => ⟨d, .plusSI x y⟩
  | .mult d x y => ⟨d, if y = .imm ⟨2⟩ then .ashift1SI x else .multSI x y⟩

def expand (code : List Assign) : List SetSI := code.map Assign.expand

def eval (code : List Assign) (s : Regs) : Option Regs :=
  some (code.foldl Assign.step s)

def execute (code : List SetSI) (s : Regs) : Option Regs :=
  some (code.foldl SetSI.step s)

def source : Profile (List Assign) := ⟨"silmaril.gimple.u32.v1", fun _ => true⟩
def selected : Profile (List SetSI) := ⟨"silmaril.rtl.si.v1", fun _ => true⟩

end Silmaril.SSA.GimpleRTL
