module

public import Silmaril.X86.PureLeaf.Defs
public import Silmaril.X86.Open9.Defs

/-! # Acyclic register-only SysV leaves -/

@[expose] public section

namespace Silmaril.X86.PureLeaf.CFG

/-- Flag definedness guaranteed on every incoming edge. BT establishes only CF.
The checker starts at `.unknown`, allowing arbitrary entry flags. -/
inductive FlagsKnown where
  | unknown | carry | comparison
  deriving DecidableEq, Repr

def FlagsKnown.level : FlagsKnown → Nat
  | .unknown => 0
  | .carry => 1
  | .comparison => 2

def FlagsKnown.allows (known : FlagsKnown) (cond : Ext.Cond) : Bool :=
  known == .comparison || (known == .carry && (cond == .b || cond == .ae))

inductive Op where
  | registers (op : RegisterOp)
  | bitTest64 (bits index : Reg)
  deriving DecidableEq, Repr

def Op.eval : Op → State → State
  | .registers op => op.eval
  | .bitTest64 bits index => fun s =>
    { s with flags := ⟨some ((s.read bits).getLsbD ((s.read index).toNat % 64)),
      none, none, none, none, none⟩ }

def Op.instructions : Op → List Ext9.Instr
  | .registers op => op.instructions.map fun i => .ext8 (.base i)
  | .bitTest64 bits index => [.new (.bt .q bits index)]

def Op.allowed (known : FlagsKnown) : Op → Bool
  | .registers op => op.allowed (known == .comparison)
  | .bitTest64 .. => true

def Op.flagsAfter (known : FlagsKnown) : Op → FlagsKnown
  | .registers (.cmpImm8 ..) | .registers (.cmp64Imm8 ..) | .registers (.cmpReg64 ..) =>
    .comparison
  | .registers (.zero32 ..) | .registers (.andMask ..) => .unknown
  | .bitTest64 .. => .carry
  | _ => known

inductive Action where
  | op (op : Op)
  | jump (target : Nat)
  | branch (cond : Ext.Cond) (taken : Nat)
  | ret
  deriving DecidableEq, Repr

/-- An instruction-sized node. Offsets refer to the exact symbol extent.
Ranks decrease on every edge, including edges to a lower byte offset. -/
structure Node where
  offset : Nat
  length : Nat
  rank : Nat
  flags : FlagsKnown
  action : Action
  deriving DecidableEq, Repr

abbrev Program := List Node

def Node.fallthrough (node : Node) : Nat := node.offset + node.length

def Node.successors (node : Node) : List Nat :=
  match node.action with
  | .op _ => [node.fallthrough]
  | .jump target => [target]
  | .branch _ taken => [taken, node.fallthrough]
  | .ret => []

def Node.flagsAfter (node : Node) : FlagsKnown :=
  match node.action with
  | .op op => op.flagsAfter node.flags
  | _ => node.flags

def Node.allowed (node : Node) : Bool :=
  match node.action with
  | .op op => op.allowed node.flags
  | .branch cond _ => node.flags.allows cond
  | _ => true

def Program.find (p : Program) (offset : Nat) : Option Node :=
  p.find? (·.offset == offset)

/-- The physical layout is a partition starting at the symbol entry. Branch
targets are looked up in this list of instruction boundaries. -/
def covers (size : Nat) : Nat → Program → Bool
  | offset, [] => offset == size
  | offset, node :: rest =>
    (node.offset == offset) && decide (0 < node.length) &&
      covers size node.fallthrough rest

def Node.delta (node : Node) (target : Nat) : Word :=
  BitVec.ofNat 64 target - BitVec.ofNat 64 node.fallthrough

def Node.displacement (node : Node) (target : Nat) : BitVec 8 :=
  (node.delta target).setWidth 8

def nearRet : Ext9.Instr := .ext8 (.base .ret)

def Node.matches (node : Node) (i : Ext9.Instr) : Bool :=
  match node.action with
  | .op op => decide (i ∈ op.instructions)
  | .jump target =>
    let rel := node.displacement target
    (rel.signExtend 64 == node.delta target) && (i == .ext8 (.base (.jmp8 rel)))
  | .branch cond target =>
    let rel := node.displacement target
    (rel.signExtend 64 == node.delta target) && (i == .ext8 (.base (.jcc8 cond rel)))
  | .ret => i == nearRet

def Node.bytes (node : Node) (f : FunctionObject) : List Byte :=
  (f.body.drop node.offset).take node.length

def Node.checkDecode (node : Node) (f : FunctionObject) : Bool :=
  match Open9.decode (node.bytes f) with
  | some (i, len) => (len == node.length) && node.matches i
  | none => false

def Node.checkEdge (node : Node) (p : Program) (target : Nat) : Bool :=
  match p.find target with
  | some next => decide (next.rank < node.rank ∧ next.flags.level ≤ node.flagsAfter.level)
  | none => false

/-- Validate the offered CFG against exact symbol bytes. Each local decoder
must consume its whole slice. Edge checks use the same boundary table for
both taken and fallthrough successors. -/
def check (f : FunctionObject) (p : Program) : Bool :=
  (f.abi == .sysv64) && f.relocationOffsets.isEmpty && (f.entryOffset == 0) &&
    covers f.body.length 0 p &&
    ((p.find 0).any fun entry => entry.flags == .unknown) &&
    p.all fun node =>
      node.checkDecode f && node.allowed && node.successors.all (node.checkEdge p)

/-- Pure effects and the next byte offset after an instruction. At RET the
offset is ignored. The flag certificate ensures branch conditions are defined. -/
def Node.advance (node : Node) (s : State) : Nat × State :=
  match node.action with
  | .op op => (node.fallthrough, op.eval s)
  | .jump target => (target, s)
  | .branch cond target =>
    (if (cond.eval s.flags).getD false then target else node.fallthrough, s)
  | .ret => (node.offset, s)

def Program.evalFrom (p : Program) : Nat → Nat → State → Option (Nat × State)
  | 0, _, _ => none
  | fuel + 1, offset, s =>
    match p.find offset with
    | none => none
    | some node =>
      if node.action = .ret then some (0, s)
      else
        let next := node.advance s
        (p.evalFrom fuel next.1 next.2).map fun (steps, result) => (steps + 1, result)

/-- Evaluate from byte zero, using the entry rank as a bound on pre-return
retirements. The count excludes the return instruction. -/
def Program.eval (p : Program) (s : State) : Option (Nat × State) :=
  (p.find 0).bind fun entry => p.evalFrom (entry.rank + 1) 0 s

end Silmaril.X86.PureLeaf.CFG
