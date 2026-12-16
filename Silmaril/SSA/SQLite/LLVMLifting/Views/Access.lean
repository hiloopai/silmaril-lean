module

public import Silmaril.SSA.SQLite.LLVMLifting.Views.Defs

/-! # Reconstructing the used pointer arguments of SQLite's LLVM bodies

An external snapshot supplies effective types, live blocks and permissions.
All projections keep the allocation and must pass in the same snapshot.
-/

@[expose] public section

namespace Silmaril.SSA.SQLite.LLVMLifting.Views

open SQLite.CallsABI.Nominal (PtrSpec Extent PtrContext Dialect DataPtr View reconstruct?)
open SimpleProfiles (Span)

/-- All pointers in these templates inhabit LLVM address space zero. -/
def object (tag : String) (extent : Extent) (nullable := false) : PtrSpec :=
  ⟨tag, 0, extent, nullable, false, false⟩

def cell (tag : String) (bytes : Nat) (write := false) : PtrSpec :=
  ⟨tag, 0, ⟨bytes, bytes⟩, false, !write, write⟩

structure Access where
  bits : BitVec 64
  spec : PtrSpec
  members : List (Nat × PtrSpec)

/-- Public handles, implementation views and scalar lvalues have separate
effective-type checks, even when their addresses coincide. -/
def getter (name : String) (p : BitVec 64) (off : Nat) : Access :=
  let value := (off, cell (fieldTag name) 4)
  if name = "sqlite3_vtab_distinct" then
    ⟨p, object info.name info.extent, [(info.extent.size, object hidden.name hidden.extent), value]⟩
  else if name = "pcache1Pagecount" then
    ⟨p, object "sqlite3_pcache" cache.extent, [(0, object cache.name cache.extent), value]⟩
  else ⟨p, object backup.name backup.extent, [value]⟩

/-- Obligations for the input object or helper argument and for the
output pointer. Unused parameters need no dereference or reconstruction. -/
def accesses (name : String) : (b : Body) → b.sig.Args → Option Access × Option Access
  | .constant .., _ | .roundup, _ => (none, none)
  | .read _ f, a => (some (getter name a.1 f.offset), none)
  | .readOrZero f, a =>
    (some ⟨a.1, object "sqlite3_str" SimpleProfiles.Nominal.strLayout.extent true,
      [(f.offset, cell "u32" 4)]⟩, none)
  | .clear o, a => (none, some ⟨o.ptr a, cell "int" 4 true, []⟩)
  | .copySize, a =>
    (some ⟨a.1, object "sqlite3_file" ⟨8, 8⟩,
      [(0, object "MemJournal" CallsABI.Nominal.Examples.journal.extent),
       (24, object "FilePoint" SimpleProfiles.Nominal.filePoint.extent),
       (24, cell "sqlite3_int64" 8)]⟩, some ⟨a.2.1, cell "sqlite_int64" 8 true, []⟩)
  | .discard _, a =>
    let parent := object "sqlite3_mutex" CallsABI.Nominal.Examples.sqliteMutexLayout.extent
    let child := object "pthread_mutex_t" CallsABI.Nominal.Examples.mutexLayout.extent
    (some ⟨a.1, parent, [(0, { child with read := true, write := true })]⟩, none)

variable {Id : Type}

/-- Candidate member packet. Creating it gives no validity evidence. -/
def member (p : DataPtr Id "void") (off : Nat) (spec : PtrSpec) : DataPtr Id spec.tag :=
  ⟨p.bits + BitVec.ofNat 64 off, p.origin.map (·.member off), spec⟩

def Access.Valid (a : Access) (d : Dialect) (ctx : PtrContext Id) (p : DataPtr Id "void") : Prop :=
  a.bits = p.bits ∧ (reconstruct? d ctx a.spec p).isSome = true ∧
  (a.bits ≠ 0#64 → ∀ m ∈ a.members, (member p m.1 m.2).valid d ctx m.2)
  deriving Decidable

def accepts (d : Dialect) (ctx : PtrContext Id) : Option Access → Option (DataPtr Id "void") → Bool
  | none, none => true
  | some a, some p => decide (a.Valid d ctx p)
  | _, _ => false

/-- Recover the LLVM span from the very same live allocation. A permitted
null or an absent operand needs no memory. -/
def span (ctx : PtrContext Id) (p : Option (DataPtr Id "void")) : Span :=
  match p.bind (fun q => q.origin.bind (fun x => ctx.live 0 x.allocation)) with
  | none => ⟨0, 0⟩
  | some b => ⟨b.base, b.size⟩

/-- Out-of-band metadata shared by both views. A typed client uses
`DataPtr.voidPtr` to package it without losing the origin or obligations. -/
structure Pointers (Id : Type) where
  src : Option (DataPtr Id "void") := none
  dst : Option (DataPtr Id "void") := none

def Pointers.Valid (ps : Pointers Id) (d : Dialect) (ctx : PtrContext Id)
    (f : Fixture) (a : f.body.sig.Args) : Prop :=
  let need := accesses f.name f.body a
  accepts d ctx need.1 ps.src = true ∧ accepts d ctx need.2 ps.dst = true
  deriving Decidable

/-- Agreement of snapshot inputs. The profile looks up a unique
allocation and offset by tag and address. Distinct tags may alias. -/
def SharedObjects (ctx : PtrContext Nat) (os : SimpleProfiles.Nominal.Objects)
    (keys : List (String × BitVec 64)) : Prop :=
  os.live = ctx.live 0 ∧ ∀ spec bits x block,
    (spec.tag, bits) ∈ keys → spec.space = 0 → ctx.fits spec bits x block →
    ∃ n, spec.extent.size ≤ n ∧ os.origin spec.tag bits = some ⟨spec.tag, 0, x, block, n⟩

/-- Project the argument tuple without dropping, permuting or merging
parameters. The inverse for used pointers requires the snapshot checks. -/
def projectArgs : (ts : List CallsABI.Nominal.Ty) → CallsABI.Nominal.Vals ts →
    CallsABI.Nominal.Vals (ts.map CallsABI.Nominal.Ty.voidPtr)
  | [], _ => ()
  | t :: ts, (v, vs) =>
    (⟨cast (congrArg CallsABI.Ty.Val (CallsABI.Nominal.void_erase t).1.symm) v.bits⟩,
      projectArgs ts vs)

variable {f : Fixture} {text : String} {d : Dialect}

/-- A successful check carries the object proof as well as the LLVM
certificate. The interpreter still checks byte grants and helper effects. -/
structure Invocation (r : Binding f text d) (v : View) (a : (v.body d.body).self.sig.Args)
    (ctx : PtrContext Id) (ps : Pointers Id) where
  pointers : ps.Valid d ctx f (r.args v a)
  rewrite : Rewrite f text (v.body d.body).eraseEnv (span ctx ps.src) (span ctx ps.dst) (r.args v a)

def Binding.validate? (r : Binding f text d) (v : View) (a : (v.body d.body).self.sig.Args)
    (ctx : PtrContext Id) (ps : Pointers Id) : Option (Invocation r v a ctx ps) :=
  if h : ps.Valid d ctx f (r.args v a) then
    (f.validate? text (v.body d.body).eraseEnv (span ctx ps.src) (span ctx ps.dst) (r.args v a)).map
      fun w => ⟨h, w⟩
  else none

end Silmaril.SSA.SQLite.LLVMLifting.Views
