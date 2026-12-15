module

public import Silmaril.Wasm.Execution.ForthEngine.Defs
public import Silmaril.Wasm.Instructions

/-! # Integer expressions over the private resident image -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step

inductive Bin
  | add | sub | mul | div | mod | and | or | xor
  deriving DecidableEq

def Bin.op : Bin → IntBinOp
  | .add => .add | .sub => .sub | .mul => .mul
  | .div => .div .signed | .mod => .rem .signed
  | .and => .and | .or => .or | .xor => .xor

def Bin.apply (x y : Cell) : Bin → Cell
  | .add => x + y | .sub => x - y | .mul => x * y
  | .div => x.sdiv y | .mod => x.srem y
  | .and => x &&& y | .or => x ||| y | .xor => x ^^^ y

def Bin.allowed (x y : Cell) : Bin → Prop
  | .div => y ≠ 0 ∧ ¬ (x = 0x80000000 ∧ y = -1)
  | .mod => y ≠ 0
  | _ => True

inductive Rel
  | eq | lt | slt

def Rel.op : Rel → IntRelOp
  | .eq => .eq | .lt => .lt .unsigned | .slt => .lt .signed

def Rel.test (x y : Cell) : Rel → Bool
  | .eq => x == y | .lt => decide (x.toNat < y.toNat) | .slt => x.slt y

inductive Term
  | const (x : Cell)
  | arg (idx : LocalIdx)
  | hdr (h : Header)
  | slot (l : Lane) (idx : Term)
  | bin (op : Bin) (x y : Term)

def Term.eval (im : Image) (args : List Cell) : Term → Cell
  | .const x => x
  | .arg idx => args[idx.toNat]?.getD 0
  | .hdr h => im (.hdr h)
  | .slot l idx => im (.slot l (idx.eval im args))
  | .bin op x y => op.apply (x.eval im args) (y.eval im args)

def headerAddr (h : Header) : Expr := [.intConst .i32 (BitVec.ofNat 32 h.offset)]

def slotAddr (l : Lane) (idx : Expr) : Expr := idx ++
  [.intConst .i32 16, .intBinOp .i32 .mul,
   .intConst .i32 (BitVec.ofNat 32 (16 + l.offset)), .intBinOp .i32 .add]

def load32 : Instr := .intLoad .i32 none ⟨0⟩ ⟨2, 0⟩
def store32 : Instr := .intStore .i32 none ⟨0⟩ ⟨2, 0⟩

def Term.emit : Term → Expr
  | .const x => [.intConst .i32 x]
  | .arg i => [.localGet i]
  | .hdr h => headerAddr h ++ [load32]
  | .slot l i => slotAddr l i.emit ++ [load32]
  | .bin op x y => x.emit ++ y.emit ++ [.intBinOp .i32 op.op]

def compare (op : Rel) (x y : Term) : Expr :=
  x.emit ++ y.emit ++ [.intRelOp .i32 op.op]

/-- No inaccessible local, out-of-bounds read or trapping arithmetic redex. -/
def Term.safe (im : Image) (args : List Cell) (pages : Nat) : Term → Prop
  | .const _ => True
  | .arg idx => idx.toNat < args.length
  | .hdr _ => True
  | .slot l idx => idx.safe im args pages ∧ (Loc.slot l (idx.eval im args)).fits pages
  | .bin op x y => x.safe im args pages ∧ y.safe im args pages ∧
      op.allowed (x.eval im args) (y.eval im args)

inductive Dest
  | hdr (h : Header)
  | slot (l : Lane) (idx : Term)

def Dest.eval (im : Image) (args : List Cell) : Dest → Loc
  | .hdr h => .hdr h
  | .slot l i => .slot l (i.eval im args)

def Dest.emit : Dest → Expr
  | .hdr h => headerAddr h
  | .slot l idx => slotAddr l idx.emit

def Dest.safe (im : Image) (args : List Cell) (pages : Nat) : Dest → Prop
  | .hdr _ => True
  | .slot l i => i.safe im args pages ∧ (Loc.slot l (i.eval im args)).fits pages

end Silmaril.Wasm.Execution.ForthEngine.Step
