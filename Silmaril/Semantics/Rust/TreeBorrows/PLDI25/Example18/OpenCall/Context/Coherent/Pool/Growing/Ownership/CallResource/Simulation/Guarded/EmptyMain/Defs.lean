module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain

open Iris Iris.Algebra
open Example18.OpenCall (Program callExpr)
open Example18.Entry (initCall retagRoot reservedChild)
open Example18.Entry.Allocation (root withCell)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership

attribute [local instance] lexOrd


abbrev address : Location := (1, 0)
abbrev rootTag : Sparse.NumericTag := 0
abbrev writerTag : Sparse.NumericTag := 1
abbrev protector : CallId := 1

def allocated : Sparse.State := withCell Sparse.empty 1 .poison
def opened : Sparse.State := initCall allocated
def protectedState : Sparse.State := retagRoot opened address rootTag protector (root rootTag)

def publicTags : TagView.Table := Iris.Std.insert ∅ rootTag .publicTag
def protectedTags : TagView.Table := Iris.Std.insert publicTags writerTag .reserved
/-- Add the single strongly ensuring access supplied by a one-byte
function-entry retag, preserving the old payload at other tags. -/
def addEnsuringAccess (old : CallResource.Payload) (tag : Sparse.NumericTag) (loc : Location) :
    CallResource.Payload :=
  let entries : CallResource.ProtectionMap := Iris.Std.insert ∅ loc (.ensuringAccess .strongly)
  Iris.Std.insert old tag entries

def payload : CallResource.Payload := addEnsuringAccess ∅ writerTag address
def openCalls : CallResource.Table := Iris.Std.insert ∅ protector ∅
def calls : CallResource.Table := Iris.Std.insert openCalls protector payload
def views : HeapView.Map := TagView.Mixed.writeByte ∅ writerTag address .poison

def publicArg : Source.Result := .val [.pointer address rootTag]

def atF (arg : Source.Expr) : Source.Expr :=
  .letE (some "returned") (.call (.val [.function "f"]) arg) (.var "returned")

/-- Empty main opens a new call and retags the pointer to a fresh allocation.
The installed callee receives the public root and writes through the protected child. -/
def mainBody : Source.Expr :=
  .letE (some "cell") (.alloc 1)
    (.letE (some "ptr") (.ref (.var "cell"))
      (.letE (some "call") .initCall
        (.letE none (.retag (.var "ptr") (.var "call") .mutable false 1 .fnEntry)
          (atF (.var "ptr")))))

def main : OpenCall.Function := ⟨"main_arg", mainBody⟩

def callee (value : Int) : OpenCall.Function :=
  External.storeThenReturn "arg" address writerTag value

def program (value : Int) : Program :=
  fun name => if name = "main" then some main else if name = "f" then some (callee value) else none

def start : Example18.Pool := ⟨[.inl (callExpr "main" (.val [.poison]))], Sparse.empty⟩
def ready : Example18.Pool := ⟨[.inl (atF publicArg.toExpr)], protectedState⟩
def position : Position WritePhase :=
  ⟨⟨protectedTags, views, views, .reserved, .poison, .poison⟩, 0, ready, ready⟩

def oldTree : Sparse.Tree := [root rootTag, reservedChild [rootTag] writerTag protector address.2]

def writtenTree : Sparse.Tree :=
  (ProtectedWrite.write oldTree protectedState.calls ⟨address, writerTag, 1⟩).getD []

def written (value : Int) : Sparse.State :=
  { OpenCall.overwrite protectedState address (.integer value) with
    blocks := replaceBlock protectedState.blocks address.1 writtenTree }

def stop (value : Int) : Example18.Pool := ⟨[.inr publicArg], written value⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain
