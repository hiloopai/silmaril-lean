module

public import Silmaril.Machine.Region.X86.SqliteStrLength.Thms
public import Silmaril.SSA.SQLite.LLVMLifting.Examples.Thms

/-! # Relating Clang LLVM IR to the GCC x86-64 length query -/

@[expose] public section

namespace Silmaril.Machine.SQLite.LLVMLifting

open Silmaril.SSA.SQLite.LLVMLifting
open Silmaril.SSA.SimpleProfiles
open Silmaril.Machine.Region.X86.SqliteStrLength
open Silmaril.X86

/-- The object, alignment and grant obligations and agreement of exactly the
four input bytes. Null needs no allocation or readable pointee. -/
def SharedLength (entry : MState) (obj : Span) (g : Grants) (h : Heap) : Prop :=
  let p := pointer entry
  p ≠ 0#64 →
    Ready obj .i32 p 24 .eight ∧ Allowed g.reads .i32 p 24 ∧
    entry.memory.readBytes (p.toNat + 24) 4 =
      some ((bytes h (window .i32 p 24)).map UInt8.toBitVec)

/-- The complete LLVM result and heap, and the zero-extended result and
unchanged memory of the x86-64 first return. -/
def LengthAgrees {W E : Type} (entry final : MState) (obj : Span) (g : Grants) (h : Heap)
    (m : Silmaril.SSA.SQLite.CallsABI.Model W E) : Prop :=
  ∃ v : BitVec 32,
    Examples.sqlite3_str_length.body.eval obj obj g h m (pointer entry, ()) = some (v, h) ∧
    final.core.read .rax = v.setWidth 64 ∧ final.memory = entry.memory

end Silmaril.Machine.SQLite.LLVMLifting
