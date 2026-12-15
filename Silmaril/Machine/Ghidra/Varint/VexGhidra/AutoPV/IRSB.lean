module
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.Scalar
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.Reverse
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.Equality

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV
open Codec
namespace IRSB

/-- Linear decoding of individual statements. PUT consumes the last SSA value. -/
inductive Stream where
  | bind (bytes : Nat) (x : Value) (k : Stream)
  | put (offset : Nat) (k : Stream)
  | invalidPut (literal : Nat) (k : Stream)
  | store (a x : Cell) (k : Stream)
  | exit (c : Cell) (pc : Nat) (k : Stream)
  | jump (pc : Nat) (k : Stream)
  | fault (width : Bool) (dead : Stream)
  | endBlock
  deriving Repr, DecidableEq

def write (d : Cell) (k : Stream) : Stream :=
  match d with
  | .slot o _ => .put o k
  | .literal _ x => .invalidPut x k

def checked (ok : Bool) (k : Stream) : Stream :=
  if ok then k else .fault true k

def build : List Op → Stream
  | [] => .endBlock
  | .unary u d a :: xs => checked (u.widths d.size a.size)
      (.bind d.size (.unary u (cell a)) (write (cell d) (build xs)))
  | .binary p d a b :: xs => checked (p.widths d.size a.size b.size)
      (.bind d.size (.binary p (cell a) (cell b)) (write (cell d) (build xs)))
  | .LOAD_RAM d a :: xs => checked (d.size == 1 && a.size == 8)
      (.bind d.size (.load (cell a)) (write (cell d) (build xs)))
  | .STORE_RAM a x :: xs => checked (a.size == 8) (.store (cell a) (cell x) (build xs))
  | [.CBRANCH t c] => checked (c.size == 1) (.exit (cell c) t .endBlock)
  | [.BRANCH t] => .jump t .endBlock
  | .CBRANCH t c :: xs => .fault false (.exit (cell c) t (build xs))
  | .BRANCH t :: xs => .fault false (.jump t (build xs))
  | .RETURN x :: xs => .fault false (.bind x.size (.unary .COPY (cell x)) (build xs))

def interpret (l : Layout) (ft : Nat) :
    Stream → Scratch → Nat → Nat → State → Except Fault Flow
  | .endBlock, s, _, _, m => .ok (.next ft s.regs m)
  | .bind n x k, s, _, _, m => do
    let (v,m) ← value l s m n x
    interpret l ft k s n v m
  | .put o k, s, n, v, m => do interpret l ft k (← assign s v (.slot o n)) n v m
  | .invalidPut .., _, _, _, _ => .error .badOperand
  | .store a x k, s, n, v, m => do
    let m ← Codec.store l m (← fetch s a) x.size (← fetch s x)
    interpret l ft k s n v m
  | .exit c t k, s, n, v, m => do
    if (← fetch s c) = 0 then interpret l ft k s n v m else return .next t s.regs m
  | .jump t _, s, _, _, m => .ok (.next t s.regs m)
  | .fault w _, _, _, _, _ => .error (if w then .badWidth else .unsupported)

def types : Stream → List Nat
  | .bind n _ k => 8*n :: types k
  | .put _ k | .invalidPut _ k | .store _ _ k | .exit _ _ k | .jump _ k | .fault _ k => types k
  | .endBlock => []

def statements (i : Nat) : Stream → List S
  | .bind n x k => .wrTmp i (encodeValue n x) :: statements (i+1) k
  | .put o k => .put o (.tmp (i-1)) :: statements i k
  | .invalidPut x k => .put 208 (.const 64 x) :: statements i k
  | .store a x k => .store .le (operand a) (operand x) :: statements i k
  | .exit c t k =>
    .exit (.op "Iop_CmpNE8" [operand c, .const 8 0]) t "Ijk_Boring" 184 :: statements i k
  | .jump t k => .exit (.const 1 1) t "Ijk_Boring" 184 :: statements i k
  | .fault w k => .put 209 (.const 1 (if w then 1 else 0)) :: statements i k
  | .endBlock => []

def parse (i : Nat) (ts : List Nat) : List S → Option Stream
  | [] => if ts.isEmpty then some .endBlock else none
  | .wrTmp j x :: ss => do
    guard (j == i)
    let w :: ws := ts | none
    return .bind (w/8) (← parseValue x) (← parse (i+1) ws ss)
  | .put o (.tmp j) :: ss => do
    guard (j == i-1)
    return .put o (← parse i ts ss)
  | .put 208 (.const 64 x) :: ss => do return .invalidPut x (← parse i ts ss)
  | .put 209 (.const 1 x) :: ss => do return .fault (x == 1) (← parse i ts ss)
  | .store .le a x :: ss => do
    return .store (← parseOperand a) (← parseOperand x) (← parse i ts ss)
  | .exit (.op "Iop_CmpNE8" [c,.const 8 0]) t "Ijk_Boring" 184 :: ss => do
    return .exit (← parseOperand c) t (← parse i ts ss)
  | .exit (.const 1 1) t "Ijk_Boring" 184 :: ss => do return .jump t (← parse i ts ss)
  | _ => none

structure Packet where
  pc : Nat
  length : Nat
  code : Option Stream
  deriving DecidableEq, Repr

def packet (i : Instr) : Packet :=
  ⟨i.pc, i.size, if i.ops = linkage then none else some (build i.ops)⟩

def assemble (p : Packet) : B :=
  let mark := Vex.Raw.Stmt.mark p.pc p.length 0
  match p.code with
  | some k =>
    { address := p.pc, types := types k, statements := mark :: statements 0 k,
      next := .const 64 (p.pc + p.length) }
  | none =>
    { address := p.pc, types := [64,64,64,64], jumpKind := "Ijk_Ret", next := .tmp 1,
      statements := [mark, .wrTmp 0 (.get 48 64), .wrTmp 1 (.load .le 64 (.tmp 0)),
        .wrTmp 2 (.op "Iop_Add64" [.tmp 0,.const 64 8]), .put 48 (.tmp 2),
        .wrTmp 3 (.op "Iop_Sub64" [.tmp 2,.const 64 128]), .abiHint (.tmp 3) 128 (.tmp 1)] }

def decode (b : B) : Option Packet := do
  let .mark pc len 0 :: ss := b.statements | none
  guard (pc == b.address && b.ipOffset == 184)
  match b.jumpKind, b.next with
  | "Ijk_Boring", .const 64 ft =>
    guard (ft == pc+len)
    return ⟨pc,len,some (← parse 0 b.types ss)⟩
  | "Ijk_Ret", .tmp 1 =>
    guard (b.types == [64,64,64,64])
    match ss with
    | [.wrTmp 0 (.get 48 64), .wrTmp 1 (.load .le 64 (.tmp 0)),
        .wrTmp 2 (.op "Iop_Add64" [.tmp 0,.const 64 8]), .put 48 (.tmp 2),
        .wrTmp 3 (.op "Iop_Sub64" [.tmp 2,.const 64 128]), .abiHint (.tmp 3) 128 (.tmp 1)] =>
      return ⟨pc,len,none⟩
    | _ => none
  | _, _ => none

def translate (i : Instr) : B := assemble (packet i)

def validate (b : B) : Option Packet := do
  let p ← decode b
  guard (assemble p = b)
  return p

def step (b : B) (l : Layout) (r : Regs) (m : State) : Except Fault Flow :=
  match validate b with
  | none => .error .unsupported
  | some ⟨_,_,none⟩ => .ok (.done r m)
  | some ⟨pc,len,some k⟩ => interpret l (pc+len) k ⟨r,[]⟩ 0 0 m

def execute (code : List B) (l : Layout) :
    Nat → Nat → Regs → State → Except Fault (Regs × State)
  | 0, _, _, _ => .error .exhausted
  | n+1, pc, r, m => do
    let some b := code.find? (·.address == pc) | throw .badPC
    match ← step b l r m with
    | .done a s => return (a,s)
    | .next t a s => execute code l n t a s

def restore (d : Cell) : Value → Op
  | .unary u a => .unary u (origin d) (origin a)
  | .binary p a b => .binary p (origin d) (origin a) (origin b)
  | .load a => .LOAD_RAM (origin d) (origin a)

def reconstruct : Stream → List Op
  | .fault false (.bind _ (.unary .COPY a) k) => .RETURN (origin a) :: reconstruct k
  | .fault _ k => reconstruct k
  | .bind n x (.put o k) => restore (.slot o n) x :: reconstruct k
  | .bind n x (.invalidPut v k) => restore (.literal n v) x :: reconstruct k
  | .store a x k => .STORE_RAM (origin a) (origin x) :: reconstruct k
  | .exit c t k => .CBRANCH t (origin c) :: reconstruct k
  | .jump t k => .BRANCH t :: reconstruct k
  | _ => []

def reverse (b : B) : Option Instr := do
  let p ← decode b
  let i := Instr.mk p.pc p.length ((p.code.map reconstruct).getD linkage)
  guard (translate i = b)
  return i

/-- Compile-time bridges between canonical images. Neither executor uses these. -/
def fromIntermediate (b : AutoPV.Block) : Option B := (recover b).map translate

def toIntermediate (b : B) : Option AutoPV.Block := (reverse b).map compile
