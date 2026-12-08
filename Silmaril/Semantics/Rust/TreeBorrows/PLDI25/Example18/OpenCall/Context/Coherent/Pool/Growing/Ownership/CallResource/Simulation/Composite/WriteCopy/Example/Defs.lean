module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Defs

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup (callEntry writerPayload writerView)
open Iris Iris.BI Iris.Std.PartialMap

attribute [local instance] lexOrd

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain (address writerTag rootTag protector written protectedState protectedTags payload publicArg)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame (Let fillPool fillPosition)

def place : Sparse.Place := ⟨address, writerTag, 1⟩
def closeCode (value : Source.Expr) : Source.Expr :=
  OpenCall.seq (.endCall (.val [.callId protector])) value

def copyLet : Let := ⟨some "loaded", closeCode (.var "loaded")⟩
def copyCode : Source.Expr := .letE copyLet.binder (.copy (.place place)) copyLet.tail
def writeCode : Source.Expr := OpenCall.seq (.write (.place place) (.val [.integer 0])) copyCode

/-- The installed callee writes and then reads the same scalar through the
tag that will be published. The actual body ignores its argument. -/
def function : OpenCall.Function := ⟨"ignored", writeCode⟩

def table : Program.Table := (∅ : Program.Table).insert "f" function

def singleton (code : Source.Expr) (state : Sparse.State) : Example18.Pool :=
  ⟨[.inl code], state⟩

def start : Example18.Pool := singleton (OpenCall.callExpr "f" (.val [])) protectedState
def pointerStart : Example18.Pool := singleton (OpenCall.callExpr "f" publicArg) protectedState
def atStore : Example18.Pool := singleton writeCode protectedState
def discard : Example18.Pool := singleton (OpenCall.seq (.val [.poison]) copyCode) (written 0)
def hole : Example18.Pool := singleton (.copy (.place place)) (written 0)
def atCopy : Example18.Pool := fillPool [copyLet] 0 hole
def bound : Example18.Pool := Copy.Selected.returned [copyLet] 0 hole [.integer 0] (written 0)
def atClose : Example18.Pool := singleton (closeCode (.val [.integer 0])) (written 0)
def closeResult : Example18.Pool :=
  singleton (OpenCall.seq (.val [.poison]) (.val [.integer 0])) Cleanup.EmptyMain.closed
def done : Example18.Pool := ⟨[.inr (.val [.integer 0])], Cleanup.EmptyMain.closed⟩

def entries : CallResource.ProtectionMap := Iris.Std.insert ∅ address (.ensuringAccess .strongly)
def base : Maps := { Maps.empty with tags := protectedTags }
def preMaps : Maps := writerMaps base protector entries writerTag address .poison .poison
def postMaps : Maps := publishedMaps { base with tags := TagView.Mixed.activateKind base.tags writerTag } protector payload writerTag

def closedMaps : Maps := { postMaps with calls := ∅ }

inductive Phase where
  | ready
  | published
  | closed

def position (phase : Phase) (pool : Example18.Pool) : Position Phase :=
  ⟨phase, 0, pool, pool⟩

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
  [Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]

local bi (IProp GF)

def world (names : Composite.Names) : Assertion GF Phase :=
  fun pos => match pos.phase with
  | .ready => WithPublicHeap names table table Eq preMaps pos.target.state pos.source.state
  | .published => Copy.Selected.world names table table Eq postMaps pos
  | .closed => Copy.Selected.world names table table Eq closedMaps pos

/-- The caller keeps its separate public root token across both effects. -/
def caller (names : Composite.Names) : IProp GF :=
  TagView.Fragment names.borrow.tags rootTag .publicTag

instance (names : Composite.Names) : Persistent (caller (GF := GF) names) := by
  unfold caller
  infer_instance

def publishedResources (names : Composite.Names) : IProp GF :=
  iprop(CallResource.Fragment names.borrow.calls protector payload ∗ caller names)

def localResources (names : Composite.Names) : Assertion GF Phase :=
  fun pos => match pos.phase with
  | .ready => iprop(CallResource.Fragment names.borrow.calls protector payload ∗
      Writer names.borrow .reserved address writerTag .poison .poison ∗ caller names)
  | .published => publishedResources names
  | .closed => caller names

def post (names : Composite.Names) : Assertion GF Phase :=
  fun pos => iprop(⌜pos.phase = .closed ∧ pos.slot = 0 ∧ pos.target = done ∧ pos.source = done ∧
      Source.StateWF pos.target.state ∧ Source.StateWF pos.source.state ∧
      CallResource.Public.Dead pos.target.state pos.source.state protector⌝ ∗
    Results names.borrow.tags names.publicCalls [.integer 0] [.integer 0] ∗ caller names)

def simulation (names : Composite.Names) : Assertion GF Phase :=
  Sim (Activation.Step (Program.denote table)) (Activation.Step (Program.denote table))
    (world names) (localResources names) (post names)

def callerFrame : Let := ⟨some "returned", .var "returned"⟩

def framedPosition (phase : Phase) (pool : Example18.Pool) : Position Phase :=
  fillPosition [callerFrame] [callerFrame] (position phase pool)

def framedPost (names : Composite.Names) : Assertion GF Phase :=
  fun pos => iprop(⌜pos.phase = .closed ∧ pos.slot = 0 ∧ pos.target = fillPool [callerFrame] 0 done ∧
      pos.source = fillPool [callerFrame] 0 done ∧
      Source.StateWF pos.target.state ∧ Source.StateWF pos.source.state ∧
      CallResource.Public.Dead pos.target.state pos.source.state protector⌝ ∗
    Results names.borrow.tags names.publicCalls [.integer 0] [.integer 0] ∗ caller names)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example
