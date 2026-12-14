module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Vex
public import Silmaril.Machine.Ghidra.Varint.Codec.Run

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom

open Vex

/-- Architectural data registers. Flags are outside the observation. -/
def regs (g : Guest) : Codec.Regs :=
  { rdi := g.rdi, rsi := g.rsi, rsp := g.rsp, rax := g.rax, rcx := g.rcx,
    rdx := g.rdx, r8 := g.r8, r9 := g.r9 }

def fault : Fault → Codec.Fault
  | .mem e => e
  | .badPC _ => .badPC
  | .exhausted => .exhausted
  | _ => .unsupported

def observe (f : Guest → Codec.Regs) :
    Except Fault (Guest × Codec.State) → Except Codec.Fault (Codec.Regs × Codec.State)
  | .ok (g,s) => .ok (f g,s)
  | .error e => .error (fault e)

def flow (f : Guest → Codec.Regs) : Except Fault Flow → Except Codec.Fault Codec.Flow
  | .ok (.next pc g s) => .ok (.next pc (f g) s)
  | .ok (.done g s) => .ok (.done (f g) s)
  | .error e => .error (fault e)

/-- Local commuting diagram for arbitrary interpreter inputs. -/
def Step (f : Guest → Codec.Regs) (b : Raw.Block) (i : Codec.Instr) : Prop :=
  b.address = i.pc ∧ ∀ l g s,
    flow f (execBlock .withMemory l b g s) = i.step l (f g) s

inductive Program (f : Guest → Codec.Regs) : List Raw.Block → List Codec.Instr → Prop where
  | nil : Program f [] []
  | cons : Step f b i → Program f bs is → Program f (b :: bs) (i :: is)

inductive Action where
  | jump (target : Nat)
  | branch (target : Nat)
  | set (value : Nat)
  | add (value : Nat)
  | advance (value : Nat)
  | wideStore
  | store
  | load
  | ret
  deriving DecidableEq

def Action.arg : Action → Nat
  | .jump n | .branch n | .set n | .add n | .advance n => n
  | _ => 0

structure Node where
  pc : Nat
  size : Nat
  action : Action
  deriving DecidableEq

def Node.valid (x : Node) : Prop :=
  0 < x.size ∧ x.size ≤ 15 ∧ x.pc + x.size < bitMod 64 ∧ x.action.arg < bitMod 64

instance (x : Node) : Decidable x.valid := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def Node.codec (x : Node) : Codec.Instr :=
  ⟨x.pc, x.size, match x.action with
  | .jump n => [.BRANCH n]
  | .branch n => [.CBRANCH n .AL]
  | .set n => [.unary .COPY .RAX (.k 8 n)]
  | .advance n => [.binary .INT_ADD .RDI .RDI (.k 8 n)]
  | .add n => [.binary .INT_ADD .RAX .RAX (.k 8 n)]
  | .wideStore => [.STORE_RAM .RDI .RAX]
  | .store => [.STORE_RAM .RDI .AL]
  | .load => [.LOAD_RAM (.u 0 1) .RDI, .unary .INT_ZEXT .RAX (.u 0 1)]
  | .ret => [.LOAD_RAM .RIP .RSP, .binary .INT_ADD .RSP .RSP (.k 8 8), .RETURN .RIP]⟩

def Node.vex (x : Node) : Raw.Block :=
  let mark := Raw.Stmt.mark x.pc x.size 0
  let block := fun types body =>
    ({ address := x.pc, types, statements := mark :: body,
       next := .const 64 (x.pc + x.size) } : Raw.Block)
  match x.action with
  | .jump n => { block [] [] with next := .const 64 n }
  | .branch n => block [8,1] [.wrTmp 0 (.get 16 8),
      .wrTmp 1 (.op "Iop_CmpNE8" [.tmp 0, .const 8 0]), .exit (.tmp 1) n "Ijk_Boring" 184]
  | .set n => block [] [.put 16 (.const 64 n)]
  | .advance n => block [64,64] [.wrTmp 0 (.get 72 64),
      .wrTmp 1 (.op "Iop_Add64" [.tmp 0, .const 64 n]), .put 72 (.tmp 1)]
  | .add n => block [64,64] [.wrTmp 0 (.get 16 64),
      .wrTmp 1 (.op "Iop_Add64" [.tmp 0, .const 64 n]), .put 16 (.tmp 1)]
  | .wideStore => block [64,64] [.wrTmp 0 (.get 72 64), .wrTmp 1 (.get 16 64),
      .store .le (.tmp 0) (.tmp 1)]
  | .store => block [64,8] [.wrTmp 0 (.get 72 64), .wrTmp 1 (.get 16 8),
      .store .le (.tmp 0) (.tmp 1)]
  | .load => block [64,8,64] [.wrTmp 0 (.get 72 64), .wrTmp 1 (.load .le 8 (.tmp 0)),
      .wrTmp 2 (.op "Iop_8Uto64" [.tmp 1]), .put 16 (.tmp 2)]
  | .ret => { block [64,64,64,64] [
      .wrTmp 0 (.get 48 64), .wrTmp 1 (.load .le 64 (.tmp 0)),
      .wrTmp 2 (.op "Iop_Add64" [.tmp 0, .const 64 8]), .put 48 (.tmp 2),
      .wrTmp 3 (.op "Iop_Sub64" [.tmp 2, .const 64 128]), .abiHint (.tmp 3) 128 (.tmp 1)]
      with next := .tmp 1, jumpKind := "Ijk_Ret" }
open Raw
mutual
def eqE (a b : Expr) : Decidable (a=b) := by
  cases a <;> cases b <;> simp only [reduceCtorEq, Expr.const.injEq, Expr.get.injEq, Expr.tmp.injEq, Expr.op.injEq, Expr.load.injEq, Expr.ite.injEq, Expr.ccall.injEq, Expr.opaque.injEq]
  all_goals repeat' first | exact inferInstance | refine @instDecidableAnd _ _ ?_ ?_ | apply eqE | apply eqL
termination_by sizeOf a
def eqL (a b : List Expr) : Decidable (a=b) := by
  cases a <;> cases b <;> simp only [reduceCtorEq, List.cons.injEq]
  all_goals repeat' first | exact inferInstance | refine @instDecidableAnd _ _ ?_ ?_ | apply eqE | apply eqL
termination_by sizeOf a
end
local instance : DecidableEq Expr := eqE
deriving instance DecidableEq for Stmt, Block

/-- Candidates are untrusted. Recognition compares the complete re-encoding. -/
def guessV (b : Block) : Node :=
  let size := match b.statements with | .mark _ k _ :: _ => k | _ => 0
  let action := match b.statements.tail with
    | [.put _ (.const _ n)] => Action.set n
    | [_, _, .exit _ n _ _] => .branch n
    | [_, .wrTmp _ (.op _ [_, .const _ n]), .put off _] => if off == 72 then .advance n else .add n
    | [_, _, .store ..] => if b.types == [64,64] then .wideStore else .store
    | [_, _, _, .put ..] => .load
    | [] => match b.next with | .const _ n => .jump n | _ => .ret
    | _ => .ret
  ⟨b.address, size, action⟩

def guessC (i : Codec.Instr) : Node :=
  ⟨i.pc, i.size, match i.ops with
    | [.BRANCH n] => .jump n
    | [.CBRANCH n _] => .branch n
    | [.unary _ _ (.k _ n)] => .set n
    | [.binary _ dst _ (.k _ n)] => if dst == .RDI then .advance n else .add n
    | [.STORE_RAM _ src] => if src == .RAX then .wideStore else .store
    | [.LOAD_RAM .., _] => .load
    | _ => .ret⟩

def translate [DecidableEq α] (guess : α → Node) (src : Node → α) (dst : Node → β) :
    List α → Option (List β)
  | [] => some []
  | a :: as =>
    let x := guess a
    if x.valid ∧ src x = a then (translate guess src dst as).map (dst x :: ·)
    else none

def toCodec := translate guessV Node.vex Node.codec
def toVex := translate guessC Node.codec Node.vex

def Paired (bs : List Block) (is : List Codec.Instr) : Prop :=
  ∃ xs : List Node, (∀ x ∈ xs, x.valid) ∧ xs.map Node.vex = bs ∧ xs.map Node.codec = is
end Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom
