module

public import Silmaril.SSA.SQLite.CallsABI.Composition
public import Silmaril.Prelude.Bytes.Digits.Defs

/-!
# Effect alphabets and finite executions for simple SSA functions

This SQLite application of **Neel Krishnaswami**'s typed SSA is new Silmaril
work. See `NOTICES/KrishnaswamiSSA` for the calculus and its source revision.
-/

@[expose] public section

namespace Silmaril.SSA.SimpleProfiles

open SQLite.CallsABI hiding Ty pthreadMutexEnter
open SQLite.CallsABI renaming Ty → Scalar

/-- Each effectful instruction has a fixed scalar prototype. -/
structure Dialect where
  Op : Type
  sig : Op → Sig

/-- A pure body cannot request any effects. -/
def scalar : Dialect := ⟨Empty, Empty.elim⟩

/-- Byte offsets from a pointer argument. All operands address the same heap. -/
inductive Access where
  | load (t : Scalar) (offset : Nat)
  | store (t : Scalar) (offset : Nat)

def Access.sig : Access → Sig
  | .load t _ => ⟨[.ptr], some t⟩
  | .store t _ => ⟨[.ptr, t], none⟩

def memory : Dialect := ⟨Access, Access.sig⟩

/-- Only sites admitted by this particular function can occur. -/
def wrappers (env : Env) : Dialect := ⟨Site env, fun site => site.decl.sig⟩

/-- Finite effect trees. A continuation can inspect the reply but has no
implicit access to the world or the trace. -/
inductive Tree (d : Dialect) (α : Type) where
  | done (a : α)
  | ask (op : d.Op) (args : (d.sig op).Args) (next : (d.sig op).Ret → Tree d α)

variable {d : Dialect} {α β : Type}

def Tree.bind (p : Tree d α) (k : α → Tree d β) : Tree d β :=
  match p with
  | .done a => k a
  | .ask op args next => .ask op args (fun r => (next r).bind k)

/-- Replace each request by an implementation in the target dialect. The
continuation is called with that implementation's reply. -/
def Tree.expand {c : Dialect}
    (impl : (op : d.Op) → (d.sig op).Args → Tree c (d.sig op).Ret) :
    Tree d α → Tree c α
  | .done a => .done a
  | .ask op args next => (impl op args).bind fun r => (next r).expand impl

/-- The entire behavior of a pure tree is its result. -/
def Tree.value : Tree scalar α → α
  | .done a => a
  | .ask op _ _ => Empty.elim op

/-- Half-open byte interval in the *absolute* address space. -/
structure Span where
  start : Nat
  size : Nat
  deriving DecidableEq, Repr

def Span.contains (s : Span) (i : Nat) : Prop :=
  s.start ≤ i ∧ i < s.start + s.size
  deriving Decidable

def Span.covers (s a : Span) : Prop :=
  s.start ≤ a.start ∧ a.start + a.size ≤ s.start + s.size
  deriving Decidable

def Span.disjoint (s a : Span) : Prop :=
  s.start + s.size ≤ a.start ∨ a.start + a.size ≤ s.start
  deriving Decidable

/-- Per-invocation read and write permissions. Overlap is allowed, including
between the pointed struct and an out-parameter. -/
structure Grants where
  reads : List Span
  writes : List Span
  deriving DecidableEq, Repr

def byteCount (t : Scalar) : Nat := t.width / 8

def window (t : Scalar) (p : BitVec 64) (offset : Nat) : Span :=
  ⟨p.toNat + offset, byteCount t⟩

/-- Reject null bases and wraparound. One grant must cover the whole access. -/
def Allowed (grants : List Span) (t : Scalar) (p : BitVec 64) (offset : Nat) : Prop :=
  p ≠ 0#64 ∧ p.toNat + offset + byteCount t ≤ 2^64 ∧
    ∃ g ∈ grants, g.covers (window t p offset)
  deriving Decidable

abbrev Heap := Nat → UInt8

def bytes (h : Heap) (s : Span) : List UInt8 :=
  (List.range s.size).map (fun i => h (s.start + i))

/-- Raw little-endian read. Permissions are checked in `Tree.runMem`. -/
def load (h : Heap) (t : Scalar) (addr : Nat) : t.Val :=
  BitVec.ofNat t.width (KBytes.leVal (bytes h ⟨addr, byteCount t⟩))

/-- Raw little-endian update of exactly one scalar's bytes. -/
def store (h : Heap) (t : Scalar) (addr : Nat) (v : t.Val) : Heap := fun i =>
  if (Span.mk addr (byteCount t)).contains i then
    (KBytes.unpack (byteCount t) v.toNat)[i - addr]?.getD 0
  else h i

/-- Sequential, nonvolatile, successful-return observation. A denied access
rejects the execution, including one whose result is unused. -/
def Tree.runMem (g : Grants) (p : Tree memory α) (h : Heap) : Option (α × Heap) :=
  match p with
  | .done a => some (a, h)
  | .ask (.load t off) (ptr, ()) next =>
    let p : BitVec 64 := ptr
    if Allowed g.reads t p off then (next (load h t (p.toNat + off))).runMem g h
    else none
  | .ask (.store t off) (ptr, v, ()) next =>
    let p : BitVec 64 := ptr
    if Allowed g.writes t p off then (next ()).runMem g (store h t (p.toNat + off) v)
    else none

variable {W E : Type} {env : Env}

/-- Concatenate complete handler traces and thread the world, even when
the caller discards a return value. Handlers may be partial or nondeterministic. -/
def Tree.runCalls (m : Model W E) : Tree (wrappers env) α → Rel W E α
  | .done a => Rel.ret a
  | .ask site args next => (Site.call site m args).bind fun v => (next v).runCalls m

/-! ## Normal forms shared by the SQLite liftings -/

def readField (t : Scalar) (p : BitVec 64) (off : Nat) : Tree memory t.Val :=
  .ask (.load t off) (p, ()) .done

def writeField (t : Scalar) (p : BitVec 64) (off : Nat) (v : t.Val) : Tree memory Unit :=
  .ask (.store t off) (p, v, ()) .done

def invoke (s : Site env) (args : s.decl.sig.Args) : Tree (wrappers env) s.decl.sig.Ret :=
  .ask s args .done

def sqlite3_libversion_number : Tree scalar (BitVec 32) := .done 3054001#32

def sqlite3_str_length (p : BitVec 64) : Tree memory (BitVec 32) :=
  if p = 0#64 then .done 0#32 else readField .i32 p 24

def memjrnlFileSize (p out : BitVec 64) : Tree memory (BitVec 32) :=
  (readField .i64 p 24).bind fun v => (writeField .i64 out 0 v).bind fun _ => .done 0#32

def pthreadMutexEnter (p : BitVec 64) : Tree (wrappers [pthreadMutexLock]) Unit :=
  (invoke lockSite (p, ())).bind fun _ => .done ()

end Silmaril.SSA.SimpleProfiles
