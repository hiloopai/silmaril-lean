module

public import Silmaril.Compiler.C.CLifting.Views.Defs
public import Silmaril.Compiler.C.CLifting.LLVM
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Views.Examples

/-! # C entry metadata for the nominal SSA programs

A second view at offset zero needs its own effective type and access
evidence. The caller supplies a second descriptor, never a replacement
allocation identity or address. All the examples use address space zero.
-/

@[expose] public section
namespace Silmaril.Compiler.C.CLifting.Views

open SSA.SimpleProfiles
open SSA.SQLite.CallsABI (Model Rel)
open SSA.SQLite.CallsABI.Nominal (PtrSpec PtrContext DataPtr reconstruct?)
open SSA.SQLite.CallsABI.Nominal renaming Dialect → LocalDialect

def fileSpec : PtrSpec := ⟨"sqlite3_file", 0, fileLayout.extent, false, false, false⟩
def journalSpec : PtrSpec := ⟨"MemJournal", 0, Nominal.endpoint.extent, false, true, false⟩
def outputSpec : PtrSpec := ⟨"sqlite_int64", 0, Nominal.sizeOut.extent, false, false, true⟩
def mutexSpec : PtrSpec := ⟨"sqlite3_mutex", 0, Nominal.mutex.outer, false, false, false⟩
abbrev lockSpec := SSA.SQLite.CallsABI.Nominal.Views.spec

abbrev Valid (d : LocalDialect) (ctx : PtrContext Nat) (s : PtrSpec) :=
  {p : DataPtr Nat s.tag // p.valid d ctx s}

/-- An untrusted request for another object view at the original location. -/
def atBase (p : DataPtr Nat "void") (metadata : PtrSpec) : DataPtr Nat "void" :=
  ⟨p.bits, p.origin, metadata⟩

/-- Check both descriptors, including object identity, bounds and access.
Do not reinterpret an allocation ID in another address space. -/
def pair? (d e : LocalDialect) (ctx : PtrContext Nat) (a b : PtrSpec)
    (p : DataPtr Nat "void") (metadata : PtrSpec) : Option (Valid d ctx a × Valid e ctx b) := do
  guard (a.space = b.space)
  let original ← reconstruct? d ctx a p
  let projected ← reconstruct? e ctx b (atBase p metadata)
  return (original, projected)

/-- Distinct tags may denote the same address. The common profile adapter
checks the tag, bits and original descriptor at every lookup. -/
def objects (s : Nominal.Schema) (ctx : PtrContext Nat)
    (a b : PtrSpec) (p q : DataPtr Nat "void") : Nominal.Objects :=
  Nominal.Objects.fromPackets s ctx (fun t _ => some (if t = a.tag then a else b))
    (fun t _ => some (if t = a.tag then p else q))

/-- The internal SSA signature takes a journal. The C ABI takes a file. -/
def sizePacket (ctx : PtrContext Nat) (file : DataPtr Nat "void") (journal : PtrSpec)
    (out : DataPtr Nat "void") (g : Grants) (h : Heap) : Option (BitVec 32 × Heap) := do
  let (_, j) ← pair? size Nominal.fileSize.locals ctx fileSpec journalSpec file journal
  let y ← reconstruct? Nominal.fileSize.locals ctx outputSpec out
  let os := objects Nominal.fileSize ctx journalSpec outputSpec j.val.voidPtr out
  Nominal.runMemory os g (Nominal.fileProgram.tree (j.val.bits, y.val.bits, ())) h

/-- Reconstruct both views in the current world. No effects or possible
finite returns are supplied for a rejected conversion. -/
def enterPacket {W E : Type} (ctx : W → PtrContext Nat) (m : Model W E)
    (p : DataPtr Nat "void") (field : PtrSpec) : Rel W E Unit := fun w tr _ w' =>
  match pair? Nominal.enter.locals Nominal.enter.locals (ctx w) mutexSpec lockSpec p field with
  | none => False
  | some (parent, member) =>
    let os := fun before => objects Nominal.enter (ctx before) mutexSpec lockSpec
      parent.val.voidPtr member.val.voidPtr
    Nominal.runHelpers os m (Nominal.enterProgram.tree (parent.val.bits, ())) w tr () w'

end Silmaril.Compiler.C.CLifting.Views
