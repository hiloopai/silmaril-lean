module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Defs

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain

open Example18.OpenCall (Program seq callExpr)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain (address writerTag protector)
open ProtectorEnd (EndPlan)
open Iris Iris.Algebra
attribute [local instance] lexOrd

def result : Source.Result := .val [.integer 17]

def freeCode : Source.Expr :=
  seq (.free (.place ⟨address, writerTag, 1⟩)) result.toExpr

def closeCode : Source.Expr :=
  seq (.endCall (.val [.callId protector])) freeCode

def alignCode : Source.Expr :=
  seq (.write (.place ⟨address, writerTag, 1⟩) (.val [.integer 0])) closeCode

def cleanup (v : Int) : Source.Expr := if v = 0 then closeCode else alignCode

def main (v : Int) : OpenCall.Function :=
  ⟨"main_arg", seq Guarded.EmptyMain.mainBody (cleanup v)⟩

def program (v : Int) : Program :=
  fun name => if name = "main" then some (main v) else Guarded.EmptyMain.program v name

/-- Finite presentation of the installed cleanup program. -/
def entryTable (value : Int) : Simulation.Program.Table :=
  (Std.ExtTreeMap.empty : Simulation.Program.Table).insert "f" (Guarded.EmptyMain.callee value)
    |>.insert "main" (main value)

/-- The installed writer has returned its actual public pointer to the
caller's anonymous let, which has yet to discard it. -/
def writerResult (value : Int) : Example18.Pool :=
  ⟨[.inl (seq Guarded.EmptyMain.publicArg.toExpr (cleanup value))], Guarded.EmptyMain.written value⟩

def checkpoint (v : Int) : Example18.Pool :=
  ⟨[.inl (cleanup v)], Guarded.EmptyMain.written v⟩

/-- A follow-on command at the publication endpoint stores the returned
pointer in an additional scalar allocation. -/
def pointerExtensionCode : Source.Expr :=
  .letE (some "x") (.alloc 1) (.write (.var "x") Guarded.EmptyMain.publicArg.toExpr)

def pointerExtension : Sparse.State :=
  Entry.Allocation.withCell (Guarded.EmptyMain.written 0) 2
    (.pointer address Guarded.EmptyMain.rootTag)

def closed : Sparse.State := { Guarded.EmptyMain.written 0 with calls := [0] }

/-- The actual selected slot immediately after EndCall, before binding poison. -/
def afterClose : Example18.Pool := ⟨[.inl (seq (.val [.poison]) freeCode)], closed⟩

def freed : Sparse.State := freeCell closed address

def stop : Example18.Pool := ⟨[.inr result], freed⟩

def activeTags : TagView.Table := TagView.Mixed.activateKind Guarded.EmptyMain.protectedTags writerTag

def publishedTags : TagView.Table :=
  Iris.Std.insert activeTags writerTag .publicTag

def plan : EndPlan := ⟨[address.1], fun _ => [address.2]⟩

def writerAt (b : Block) (off : Int) : Option Tag :=
  if (b, off) = address then some [Guarded.EmptyMain.rootTag, writerTag] else none

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain
