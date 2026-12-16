module

public import Silmaril.SSA.Selection.Defs

/-! A scheduled LLVM SelectionDAG fragment. Value operands project result 0
of an i32 producer. CopyToReg produces chain 0 and glue 1. The block exit
consumes the root chain and can be glued to the last copy. -/

@[expose] public section
namespace Silmaril.SSA.SelectionDAG
open Selection
open Lean (ToJson FromJson)

/-- Legalized, flag-free i32 arithmetic. Operands are node numbers. -/
inductive Op where
  | add (x y : Nat)
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Opcodes of an abstract target without condition codes. -/
inductive MachineOp where
  | addRR (x y : Nat)
  | shl1 (x : Nat)
  deriving Repr, DecidableEq, ToJson, FromJson

def Op.select : Op → MachineOp
  | .add x y => if x = y then .shl1 x else .addRR x y

def Op.inputs : Op → List Nat
  | .add x y => [x, y]

def MachineOp.inputs : MachineOp → List Nat
  | .addRR x y => [x, y]
  | .shl1 x => [x]

def Op.eval (v : Regs) : Op → Word
  | .add x y => v x + v y

def MachineOp.eval (v : Regs) : MachineOp → Word
  | .addRR x y => v x + v y
  | .shl1 x => v x <<< 1

/-- Explicit nodes start at 1. Node 0 is the implicit entry chain.
Live-ins always read the block's incoming register snapshot. -/
inductive Node (A : Type) where
  | liveIn (reg : Nat)
  | constant (value : Literal)
  | compute (op : A)
  | copyToReg (chain value reg : Nat)
  deriving Repr, DecidableEq, ToJson, FromJson

def Node.select : Node Op → Node MachineOp
  | .liveIn r => .liveIn r
  | .constant k => .constant k
  | .compute op => .compute op.select
  | .copyToReg c v r => .copyToReg c v r

structure DAG (A : Type) where
  nodes : List (Node A)
  root : Nat
  glue : Option Nat
  deriving Repr, DecidableEq, ToJson, FromJson

def DAG.select (d : DAG Op) : DAG MachineOp :=
  ⟨d.nodes.map Node.select, d.root, d.glue⟩

variable {A : Type}

/-- Types of the numbered results of a node. -/
inductive ResultType where
  | i32
  | chain
  | glue
  deriving Repr, DecidableEq

def Node.results : Node A → List ResultType
  | .copyToReg .. => [.chain, .glue]
  | _ => [.i32]

/-- Look up a (producer, result number) pair, including the implicit entry. -/
def DAG.result? (d : DAG A) (producer port : Nat) : Option ResultType :=
  match producer with
  | 0 => [ResultType.chain][port]?
  | n + 1 => d.nodes[n]?.bind fun node => node.results[port]?

/-- Only completed data producers enter 'words'. Every copy must consume
the latest chain. Glue pins its producer immediately before the exit. -/
def checkFrom (inputs : A → List Nat) (root : Nat) (glue : Option Nat)
    (i chain : Nat) (words : List Nat) : List (Node A) → Bool
  | [] => root == chain && match glue with
    | none => true
    | some g => g != 0 && g == chain && g + 1 == i
  | .copyToReg c v _ :: ns =>
    c == chain && words.contains v && checkFrom inputs root glue (i + 1) i words ns
  | .compute op :: ns =>
    (inputs op).all words.contains && checkFrom inputs root glue (i + 1) chain (i :: words) ns
  | _ :: ns => checkFrom inputs root glue (i + 1) chain (i :: words) ns

def DAG.valid (inputs : A → List Nat) (d : DAG A) : Bool :=
  checkFrom inputs d.root d.glue 1 0 [] d.nodes

/-- Evaluate once per scheduled node. Only copies modify the outgoing file. -/
def evalFrom (eval : Regs → A → Word) (incoming : Regs)
    (i : Nat) (values outgoing : Regs) : List (Node A) → Regs
  | [] => outgoing
  | .liveIn r :: ns => evalFrom eval incoming (i + 1) (write values i (incoming r)) outgoing ns
  | .constant k :: ns => evalFrom eval incoming (i + 1) (write values i k.bits) outgoing ns
  | .compute op :: ns =>
    evalFrom eval incoming (i + 1) (write values i (eval values op)) outgoing ns
  | .copyToReg _ v r :: ns => evalFrom eval incoming (i + 1) values (write outgoing r (values v)) ns

/-- Check all edges before evaluating. No missing data operand is read
as zero by either admitted profile. -/
def DAG.run (inputs : A → List Nat) (eval : Regs → A → Word)
    (d : DAG A) (s : Regs) : Option Regs :=
  if d.valid inputs then some (evalFrom eval s 1 (fun _ => 0) s d.nodes) else none

def source : Profile (DAG Op) := ⟨"silmaril.dag.i32.v1", DAG.valid Op.inputs⟩
def selected : Profile (DAG MachineOp) :=
  ⟨"silmaril.selected.i32.v1", DAG.valid MachineOp.inputs⟩

def eval := DAG.run Op.inputs Op.eval
def execute := DAG.run MachineOp.inputs MachineOp.eval

end Silmaril.SSA.SelectionDAG
