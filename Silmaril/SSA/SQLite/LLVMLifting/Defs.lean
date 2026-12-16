module

public import Silmaril.SSA.SQLite.LLVMLifting.Text.Defs
public import Silmaril.SSA.SimpleProfiles.Defs
public import Silmaril.SSA.MLIR.LLVM.Defs

/-! # Defined LLVM observations and lowering to simple SSA profiles

A new Silmaril application of **Neel Krishnaswami**'s typed SSA.
Arguments and heap bytes are defined. No undef, freeze, volatile or racing
accesses. A span designates the live object of the corresponding pointer.
Clients establish provenance, initialization and compatibility with TBAA.
-/

@[expose] public section

namespace Silmaril.SSA.SQLite.LLVMLifting

open SQLite.CallsABI SimpleProfiles
open Silmaril.MLIR

def i32 : Arith.Width := ⟨32, by decide⟩

def constantBlock (v : BitVec 32) : LLVM.Block [] i32 :=
  .letOp (.constant v) (.ret .here)

/-- On defined inputs, a violated no-wrap flag produces poison (none).
Only the two flags legal on scalar add are representable here. -/
def add? {n : Nat} (nsw nuw : Bool) (x y : BitVec n) : Option (BitVec n) :=
  if (nsw && x.saddOverflow y) || (nuw && x.uaddOverflow y) then none
  else (LLVM.BinOp.add.eval x y).toOption

/-- Propagate poison through the mask, then check the half-open unsigned
return range [0, -7) of sqlite3MemRoundup. -/
def roundup? (x : BitVec 32) : Option (BitVec 32) := do
  let sum ← add? true false x 7
  let result := sum &&& 0xfffffff8#32
  if result.toNat < 0xfffffff9 then some result else none

/-- A sufficient inbounds condition for a single nonnegative signed i64
index into i8, address space zero. The computed pointer may be one-past. -/
def Inbounds (obj : Span) (p : BitVec 64) (off : Nat) : Prop :=
  0 < obj.start ∧ obj.start ≤ p.toNat ∧ off < 2^63 ∧
  p.toNat + off ≤ obj.start + obj.size ∧ obj.start + obj.size ≤ 2^64 ∧
  p.toNat + off < 2^64
  deriving Decidable

/-- Only defined, object-based pointers are admitted. -/
def gep? (obj : Span) (p : BitVec 64) (off : Nat) : Option (BitVec 64) :=
  if Inbounds obj p off then some (p + BitVec.ofNat 64 off) else none

def Fits (obj : Span) (t : CallsABI.Ty) (addr : Nat) (align : Alignment) : Prop :=
  obj.covers ⟨addr, byteCount t⟩ ∧ addr % align.bytes = 0
  deriving Decidable

def Ready (obj : Span) (t : CallsABI.Ty) (p : BitVec 64) (off : Nat) (align : Alignment) : Prop :=
  Inbounds obj p off ∧ Fits obj t (p.toNat + off) align
  deriving Decidable

/-- Check the *computed* address before reading any bytes. -/
def load? (obj : Span) (g : Grants) (h : Heap) (t : CallsABI.Ty) (p : BitVec 64)
    (off : Nat) (align : Alignment) : Option t.Val := do
  let addr ← gep? obj p off
  if Fits obj t addr.toNat align ∧ Allowed g.reads t addr 0 then
    some (load h t addr.toNat)
  else none

/-- Both supported stores target the output pointer directly. -/
def store? (obj : Span) (g : Grants) (h : Heap) (t : CallsABI.Ty) (p : BitVec 64)
    (align : Alignment) (v : t.Val) : Option Heap :=
  if Ready obj t p 0 align ∧ Allowed g.writes t p 0 then
    some (store h t p.toNat v)
  else none

def Output.params : Output → List CallsABI.Ty
  | .second => [.ptr, .ptr]
  | .fourth => [.ptr, .ptr, .i32, .ptr]

def Output.ptr : (out : Output) → Vals out.params → BitVec 64
  | .second, a => a.2.1
  | .fourth, a => a.2.2.2.1

def Mutex.decl (c : Mutex) : Decl :=
  ⟨.foreign c.symbol, .sysv64, ⟨[.ptr], some .i32⟩⟩

def Body.sig : Body → Sig
  | .constant .. => ⟨[], some .i32⟩
  | .roundup => ⟨[.i32], some .i32⟩
  | .read .. | .readOrZero .. => ⟨[.ptr], some .i32⟩
  | .clear out => ⟨out.params, some .i32⟩
  | .copySize => ⟨[.ptr, .ptr], some .i32⟩
  | .discard _ => ⟨[.ptr], none⟩

def Body.Permitted (env : Env) : Body → Prop
  | .discard c => Admits env c.decl
  | _ => True

instance (env : Env) (b : Body) : Decidable (b.Permitted env) := by
  cases b <;> unfold Body.Permitted <;> infer_instance

inductive Kind where
  | pure | mem | helper

def Body.kind : Body → Kind
  | .constant .. | .roundup => .pure
  | .discard _ => .helper
  | _ => .mem

def Kind.dialect (env : Env) : Kind → Dialect
  | .pure => scalar
  | .mem => memory
  | .helper => wrappers env

/-- Poison or denied access yields no defined result. Calls retain the whole
finite return relation, including all events and the post-state. -/
def Kind.Obs (W E R : Type) : Kind → Type
  | .pure => Option R
  | .mem => Option (R × Heap)
  | .helper => Rel W E R

variable {W E : Type}

def Kind.observe {R : Type} {env : Env} (g : Grants) (h : Heap) (m : Model W E) :
    (k : Kind) → Tree (k.dialect env) R → k.Obs W E R
  | .pure, tree => some tree.value
  | .mem, tree => tree.runMem g h
  | .helper, tree => tree.runCalls m

/-- Source evaluation of the exact LLVM forms. The phi selects its incoming
value by predecessor. In particular the null arm never executes the load. -/
def Body.eval (src dst : Span) (g : Grants) (h : Heap) (m : Model W E) :
    (b : Body) → b.sig.Args → b.kind.Obs W E b.sig.Ret
  | .constant _ v, _ => ((constantBlock v).eval .nil).toOption
  | .roundup, a => roundup? a.1
  | .read _ f, a => (load? src g h .i32 a.1 f.offset f.align).map (fun v => (v, h))
  | .readOrZero f, a =>
    let p : BitVec 64 := a.1
    if p = 0#64 then some (0#32, h)
    else (load? src g h .i32 a.1 f.offset f.align).map (fun v => (v, h))
  | .clear out, a => (store? dst g h .i32 (out.ptr a) .four 0#32).map (fun h' => (0#32, h'))
  | .copySize, a =>
    (load? src g h .i64 a.1 24 .eight).bind fun v =>
      (store? dst g h .i64 a.2.1 .eight v).map fun h' => (0#32, h')
  | .discard c, a => fun w tr _ w' => ∃ reply, (m c.decl).run a w tr reply w'

/-- Erasure obligations beyond the common profile's grant checks. -/
def Body.Safe (src dst : Span) : (b : Body) → b.sig.Args → Prop
  | .constant .., _ | .discard .., _ => True
  | .roundup, a => BitVec.saddOverflow a.1 7#32 = false
  | .read _ f, a => Ready src .i32 a.1 f.offset f.align
  | .readOrZero f, a =>
    let p : BitVec 64 := a.1
    p ≠ 0#64 → Ready src .i32 p f.offset f.align
  | .clear out, a => Ready dst .i32 (out.ptr a) 0 .four
  | .copySize, a => Ready src .i64 a.1 24 .eight ∧ Ready dst .i64 a.2.1 0 .eight

instance (src dst : Span) (b : Body) (a : b.sig.Args) : Decidable (b.Safe src dst a) := by
  cases b <;>
    dsimp only [Body.Safe, Body.sig, Sig.Args, Vals, CallsABI.Ty.Val, CallsABI.Ty.width] at * <;>
    infer_instance

/-- A call cannot be constructed without the matching site in this body's
environment. Pure and memory bodies have no call instructions. -/
def Body.lower (env : Env) :
    (b : Body) → b.Permitted env → b.sig.Args → Tree (b.kind.dialect env) b.sig.Ret
  | .constant _ v, _, _ => .done v
  | .roundup, _, a =>
    let x : BitVec 32 := a.1
    .done ((x + 7#32) &&& 0xfffffff8#32)
  | .read _ f, _, a => readField .i32 a.1 f.offset
  | .readOrZero f, _, a =>
    let p : BitVec 64 := a.1
    if p = 0#64 then .done 0#32 else readField .i32 a.1 f.offset
  | .clear out, _, a => (writeField .i32 (out.ptr a) 0 0#32).bind fun _ => .done 0#32
  | .copySize, _, a => memjrnlFileSize a.1 a.2.1
  | .discard c, ok, a => (invoke ⟨c.decl, ok⟩ a).bind fun _ => .done ()

/-- A certificate for one invocation. The common permissions on bytes and the
handler precondition remain checked by the target, even after erasure. -/
structure Rewrite (f : Fixture) (text : String) (env : Env) (src dst : Span)
    (a : f.body.sig.Args) : Type where
  spelling : f.body.render f.name = text
  permitted : f.body.Permitted env
  safe : f.body.Safe src dst a

def Fixture.validate? (f : Fixture) (text : String) (env : Env) (src dst : Span)
    (a : f.body.sig.Args) : Option (Rewrite f text env src dst a) :=
  if ok : f.emitted = text ∧ f.body.Permitted env ∧ f.body.Safe src dst a then
    some ⟨f.checked.trans ok.1, ok.2.1, ok.2.2⟩
  else none

def Rewrite.tree {f : Fixture} {text : String} {env : Env} {src dst : Span}
    {a : f.body.sig.Args} (r : Rewrite f text env src dst a) :
    Tree (f.body.kind.dialect env) f.body.sig.Ret :=
  f.body.lower env r.permitted a

end Silmaril.SSA.SQLite.LLVMLifting
