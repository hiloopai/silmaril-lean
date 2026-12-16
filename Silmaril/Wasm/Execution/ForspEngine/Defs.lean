module

public import Silmaril.Wasm.Execution.ForthEngine.Defs
public import Silmaril.Calculi.Forsp.Defs

/-! # Private memory layout of the resident Forsp engine -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForspEngine

abbrev Cell := ForthEngine.Cell
abbrev Handle := Cell
abbrev Atom := Cell
abbrev Image := ForthEngine.Image
abbrev Loc := ForthEngine.Loc
abbrev Status := ForthEngine.Status

def base : Cell := 32
def quoteAtom : Atom := 0
def truthAtom : Atom := 1

/-- Counts, independent of physical memory growth. -/
structure Bounds where
  nodes : Cell
  stack : Cell
  frames : Cell
  deriving Repr, DecidableEq

def Bounds.valid (b : Bounds) : Prop :=
  b.nodes ≤ 0x07ffffef ∧ b.stack ≤ ForthEngine.maxSlots ∧ b.frames ≤ 0x07ffffff

instance (b : Bounds) : Decidable b.valid := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def Bounds.growing : Bounds := ⟨0x07ffffef, ForthEngine.maxSlots, 0x07ffffff⟩

/-- Exclusive end of the node region, in slots. -/
def Bounds.limit (b : Bounds) : Cell := base + 2 * b.nodes

inductive Tag
  | nil | sym | data | pair | closure | prim | linked | binding | output | input
  deriving Repr, DecidableEq

def Tag.code : Tag → Cell
  | .nil => 0 | .sym => 1 | .data => 2 | .pair => 3 | .closure => 4
  | .prim => 5 | .linked => 6 | .binding => 7 | .output => 8 | .input => 9

inductive Field
  | tag | x | y | z
  deriving Repr, DecidableEq

def Field.loc (h : Handle) : Field → Loc
  | .tag => .slot .op h
  | .x => .slot .imm h
  | .y => .slot .op (h + 1)
  | .z => .slot .imm (h + 1)

structure Node where
  tag : Cell
  x : Cell := 0
  y : Cell := 0
  z : Cell := 0
  deriving Repr, DecidableEq

abbrev Heap := Handle → Node

def heap (im : Image) (h : Handle) : Node :=
  ⟨im (Field.loc h .tag), im (Field.loc h .x), im (Field.loc h .y), im (Field.loc h .z)⟩

/-- Handle zero is both the nil object and the empty list of bindings. -/
def Node.nil : Node := ⟨0, 0, 0, 0⟩

def Node.number (n : Node) : Int64 := Int64.ofBitVec (n.y ++ n.x)

/-- Compare allocated values by logical label within one tag. -/
def Node.equal (a b : Node) : Bool :=
  a.tag == b.tag &&
    (if a.tag == 0 then true
     else if a.tag == 3 || a.tag == 4 then a.z == b.z
     else if a.tag == 2 then a.x == b.x && a.y == b.y
     else a.x == b.x)

def nativeCode : Calculi.Forsp.Reference.Prim → Cell
  | .push => 0 | .pop => 1 | .cons => 2 | .car => 3 | .cdr => 4 | .eq => 5
  | .cswap => 6 | .tag => 7 | .read => 8 | .print => 9 | .stack => 10 | .env => 11
  | .sub => 12 | .mul => 13 | .nand => 14 | .lsh => 15 | .rsh => 16

def evalCode : Cell := 17
def applyCode : Cell := 18

inductive Reg
  | mode | env | rest | fresh | fault | detail | input | output | cursor | name
  | stageX | stageY | stageZ | flags | count | acc | work | source
  deriving Repr, DecidableEq

/-- Only the opcode lane is used for registers. Slots zero and one hold nil. -/
def Reg.index : Reg → Cell
  | .mode => 2 | .env => 3 | .rest => 4 | .fresh => 5 | .fault => 6 | .detail => 7
  | .input => 8 | .output => 9 | .cursor => 10 | .name => 11 | .stageX => 12
  | .stageY => 13 | .stageZ => 14 | .flags => 15 | .count => 16 | .acc => 17
  | .work => 18 | .source => 19

def Reg.loc (r : Reg) : Loc := .slot .op r.index

inductive Mode
  | cold | idle | code | force | resolve | lookup | done | fault | snapshot | read
  deriving Repr, DecidableEq

def Mode.codeOf : Mode → Cell
  | .cold => 0 | .idle => 1 | .code => 2 | .force => 3 | .resolve => 4 | .lookup => 5
  | .done => 6 | .fault => 7 | .snapshot => 8 | .read => 9

/-- In fault mode, detail identifies the unbound atom or a provider-specific error. -/
inductive Fault
  | unbound | missingQuote | improperCode | underflow | expectedSymbol | expectedPair
  | endOfInput | foreign
  deriving Repr, DecidableEq

def Fault.code : Fault → Cell
  | .unbound => 1 | .missingQuote => 2 | .improperCode => 3 | .underflow => 4
  | .expectedSymbol => 5 | .expectedPair => 6 | .endOfInput => 7 | .foreign => 8

/-- Physical extents only. Untrusted roots and child pointers require checks
before dereference. Graph well-formedness is a separate semantic invariant. -/
structure Live (b : Bounds) (im : Image) (pages : Nat) : Prop where
  heap : (im (.hdr .len)).toNat < pages * 4096
  data : (im (.hdr .sp)).toNat < pages * 4096
  returns : 2 * (im (.hdr .rp)).toNat < pages * 4096
  heapLimit : im (.hdr .len) ≤ b.limit
  stackLimit : im (.hdr .sp) ≤ b.stack
  frameLimit : im (.hdr .rp) ≤ b.frames
  even : (im (.hdr .len)).toNat % 2 = 0

end Silmaril.Wasm.Execution.ForspEngine
