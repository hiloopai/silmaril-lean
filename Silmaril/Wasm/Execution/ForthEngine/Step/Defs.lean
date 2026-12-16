module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Operand
public import Silmaril.Wasm.Execution.ForthEngine.Room.Defs

/-! # Core bodies for a resident Forth interpreter

Only the bounds and builtin adapter are specialized. Program fetch, dispatch,
operand access and all stack updates happen in the emitted Core instructions.
-/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step

/-- A commit names the highest new slot, if any. Writes use pre-step
values and take effect left to right after space has been granted. -/
inductive Plan
  | done (status : Status)
  | commit (need : Option Cell) (writes : List (Loc × Cell))
  | external (id : Cell)
  deriving DecidableEq, Repr

def applyWrites (im : Image) (ws : List (Loc × Cell)) : Image :=
  ws.foldl (fun m w => m.put w.1 w.2) im

abbrev Write := Dest × Term

def snapshot (im : Image) (args : List Cell) (ws : List Write) : List (Loc × Cell) :=
  ws.map (fun w => (w.1.eval im args, w.2.eval im args))

/-- Push the first destination/value pair last so the first store consumes it.
No write can affect evaluation of another operand. -/
def prepare : List Write → Expr
  | [] => []
  | (loc, v) :: ws => prepare ws ++ loc.emit ++ v.emit

def answer (s : Status) : Expr := [.intConst .i32 s.code]

def writeBody (ws : List Write) : Expr :=
  prepare ws ++ List.replicate ws.length store32 ++ answer .ok

def branch (cond yes no : Expr) : Expr :=
  cond ++ [.if_ (.value (.num (.int .i32))) yes no]

inductive Cmd
  | done (s : Status)
  | commit (need : Option Term) (writes : List Write)
  | test (op : Rel) (x y : Term) (yes no : Cmd)
  | external

def pc : Term := .hdr .pc
def len : Term := .hdr .len
def sp : Term := .hdr .sp
def rp : Term := .hdr .rp
def imm : Term := .slot .imm pc

def Cmd.plan (im : Image) (args : List Cell) : Cmd → Plan
  | .done s => .done s
  | .commit need ws => .commit (need.map (Term.eval im args)) (snapshot im args ws)
  | .test op x y yes no =>
    if op.test (x.eval im args) (y.eval im args) then yes.plan im args else no.plan im args
  | .external => .external (imm.eval im args)

def Cmd.emit (ext : Expr) : Cmd → Expr
  | .done s => answer s
  | .commit none ws => writeBody ws
  | .commit (some i) ws => branch (Room.emit i.emit) (answer .allocation) (writeBody ws)
  | .test op x y yes no => branch (compare op x y) (yes.emit ext) (no.emit ext)
  | .external => ext

def next (t : Term) : Term := .bin .add t (.const 1)
def back (t : Term) (n : Cell) : Term := .bin .sub t (.const n)
def cell (n : Cell) : Term := .slot .data (back sp n)
def putCell (n : Cell) (v : Term) : Write := (.slot .data (back sp n), v)

def advance : Write := (.hdr .pc, next pc)
def pop : Write := (.hdr .sp, back sp 1)

def require (n : Cell) (body : Cmd) : Cmd :=
  .test .lt sp (.const n) (.done .underflow) body

def target (t : Term) (body : Cmd) : Cmd :=
  .test .lt t len body (.done .badPC)

def pushCell (b : Bounds) (v : Term) (tail : List Write) : Cmd :=
  .test .lt sp (.const b.data)
    (.commit (some sp) ((.slot .data sp, v) :: (.hdr .sp, next sp) :: tail))
    (.done .dataLimit)

def reduce (v : Term) : Cmd := .commit none [putCell 2 v, pop, advance]

def binary (op : Bin) : Cmd := require 2 (reduce (.bin op (cell 2) (cell 1)))

def flag (op : Rel) : Cmd := require 2 <|
  .test op (cell 2) (cell 1) (reduce (.const (-1))) (reduce (.const 0))

def quotient : Cmd :=
  let body := reduce (.bin .div (cell 2) (cell 1))
  require 2 <|
    .test .eq (cell 1) (.const 0) (.done .divZero) <|
    .test .eq (cell 2) (.const 0x80000000)
      (.test .eq (cell 1) (.const (-1)) (.done .divOverflow) body) body

/-- Use saturated subtraction on the static bound. The runtime capacity
test cannot wrap, even for a zero bound. Request the highest new slot. -/
def duplicatePair (b : Bounds) : Cmd :=
  .test .lt sp (.const (BitVec.ofNat 32 (b.data.toNat - 1)))
    (.commit (some (next sp))
      [(.slot .data sp, cell 2), (.slot .data (next sp), cell 1),
       (.hdr .sp, next (next sp)), advance])
    (.done .dataLimit)

def replaceTop (x : Cell) : Cmd := .commit none [putCell 1 (.const x), advance]

def instruction (b : Bounds) : Op → Cmd
  | .halt => .done .halt
  | .lit => pushCell b imm [advance]
  | .dup => require 1 (pushCell b (cell 1) [advance])
  | .drop => require 1 (.commit none [pop, advance])
  | .swap => require 2 (.commit none [putCell 1 (cell 2), putCell 2 (cell 1), advance])
  | .over => require 2 (pushCell b (cell 2) [advance])
  | .rot => require 3 (.commit none [putCell 1 (cell 3), putCell 2 (cell 1), putCell 3 (cell 2), advance])
  | .zeroEq => require 1 (.test .eq (cell 1) (.const 0) (replaceTop (-1)) (replaceTop 0))
  | .nip => require 2 (reduce (cell 1))
  | .tuck => require 2 (pushCell b (cell 1) [putCell 1 (cell 2), putCell 2 (cell 1), advance])
  | .twoDup => require 2 (duplicatePair b)
  | .twoDrop => require 2 (.commit none [(.hdr .sp, back sp 2), advance])
  | .add => binary .add
  | .sub => binary .sub
  | .mul => binary .mul
  | .eq => flag .eq
  | .lt => flag .slt
  | .div => quotient
  | .mod => require 2 (.test .eq (cell 1) (.const 0) (.done .divZero)
      (reduce (.bin .mod (cell 2) (cell 1))))
  | .and => binary .and
  | .or => binary .or
  | .xor => binary .xor
  | .jump => target imm (.commit none [(.hdr .pc, imm)])
  | .jz => require 1 (.test .eq (cell 1) (.const 0)
      (target imm (.commit none [pop, (.hdr .pc, imm)]))
      (.commit none [pop, advance]))
  | .call => target imm (.test .lt rp (.const b.returns)
      (.commit (some rp) [(.slot .ret rp, next pc), (.hdr .rp, next rp), (.hdr .pc, imm)])
      (.done .returnLimit))
  | .ret =>
    let addr := Term.slot .ret (back rp 1)
    .test .eq rp (.const 0) (.done .halt)
      (target addr (.commit none [(.hdr .rp, back rp 1), (.hdr .pc, addr)]))
  | .builtin => .external

def stepPlan (b : Bounds) (im : Image) : Plan :=
  if (im (.hdr .pc)).toNat < (im (.hdr .len)).toNat then
    match Op.decode (im (.slot .op (im (.hdr .pc)))) with
    | some op => (instruction b op).plan im []
    | none => .done .badOp
  else .done .badPC

/-! ## Wasm dispatch

Every unsigned opcode follows at most five comparisons. Tag 22 and
the full interval starting at 28 remain invalid.
-/

inductive Choice
  | leaf (op : Op)
  | invalid
  | split (cut : Cell) (left right : Choice)

def Choice.pick (tag : Cell) : Choice → Option Op
  | .leaf o => some o
  | .invalid => none
  | .split k l r => if tag.toNat < k.toNat then l.pick tag else r.pick tag

def Choice.command (b : Bounds) : Choice → Cmd
  | .leaf o => instruction b o
  | .invalid => .done .badOp
  | .split k l r => .test .lt (.slot .op pc) (.const k) (l.command b) (r.command b)

def choices : Choice :=
  let pair := fun (a b : Op) => Choice.split b.tag (.leaf a) (.leaf b)
  let four := fun (a b c d : Op) => Choice.split c.tag (pair a b) (pair c d)
  .split 16
    (.split 8
      (.split 4 (four .halt .lit .dup .drop) (four .swap .over .add .sub))
      (.split 12 (four .mul .eq .lt .jump) (four .jz .call .ret .builtin)))
    (.split 23
      (.split 20 (four .div .mod .and .or) (.split 22 (pair .xor .rot) .invalid))
      (.split 26 (.split 25 (pair .zeroEq .nip) (.leaf .tuck))
        (.split 28 (pair .twoDup .twoDrop) .invalid)))

def stepCmd (b : Bounds) : Cmd := target pc (choices.command b)
def stepBody (b : Bounds) (external : Expr) : Expr := (stepCmd b).emit external

/-! ## Loading and reusing a resident program -/

def resetCmd : Cmd := .commit none
  [(.hdr .pc, .const 0), (.hdr .sp, .const 0), (.hdr .rp, .const 0), (.hdr .len, .const 0)]

def appendCmd (b : Bounds) : Cmd :=
  .test .lt len (.const b.code)
    (.commit (some len)
      [(.slot .op len, .arg ⟨0⟩), (.slot .imm len, .arg ⟨1⟩), (.hdr .len, next len)])
    (.done .codeLimit)

def pushCmd (b : Bounds) : Cmd := pushCell b (.arg ⟨0⟩) []

def enterCmd : Cmd :=
  target (.arg ⟨0⟩) (.commit none [(.hdr .pc, .arg ⟨0⟩), (.hdr .rp, .const 0)])

def resetBody : Expr := resetCmd.emit []
def appendBody (b : Bounds) : Expr := (appendCmd b).emit []
def pushBody (b : Bounds) : Expr := (pushCmd b).emit []
def enterBody : Expr := enterCmd.emit []
def depthBody : Expr := sp.emit
def pcBody : Expr := pc.emit

def peekCell : Term := .slot .data (.bin .sub (back sp 1) (.arg ⟨0⟩))

def peekBody : Expr :=
  compare .lt (.arg ⟨0⟩) sp ++ [.if_ (.value (.num (.int .i64)))
    (peekCell.emit ++ [.convert (.extend .unsigned)]) [.intConst .i64 (-1)]]

end Silmaril.Wasm.Execution.ForthEngine.Step
