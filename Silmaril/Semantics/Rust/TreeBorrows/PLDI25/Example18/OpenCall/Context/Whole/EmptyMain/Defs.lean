module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain

open OpenCall (Program Function seq callExpr)
open Entry.Allocation (cell withCell newPlace)

@[expose] def referent : Sparse.Place := cell Sparse.empty 1
@[expose] def seed : Sparse.Scalar := .integer 5
@[expose] def prepared : Sparse.State := withCell Sparse.empty 1 seed
@[expose] def view : HeapletView := ⟨fun _ => False, fun _ _ => False⟩
@[expose] def owners : CallMap := fun _ => none

@[expose] def noWrites (_ : Sparse.Place) : Prop := False
@[expose] def fArg : Source.Result := .val [.integer 7]
@[expose] def gArg : Source.Result := .val [.integer 9]

@[expose] def arguments : Environment :=
  [("f_closure_arg", fArg, fArg), ("g_closure_arg", gArg, gArg)]

@[expose] def pointer : Sparse.Scalar := .pointer referent.location referent.tag
@[expose] def bindings : Environment :=
  install (some "i") (.val [pointer], .val [pointer]) arguments

@[expose] def caller (target : Bool) : Source.Expr :=
  Entry.Allocation.entryExpr pointer fArg gArg target

@[expose] def closedBody (target : Bool) : Source.Expr :=
  close (side Prod.fst arguments) (expression target)

@[expose] def body (target : Bool) : Source.Expr :=
  .letE (some "referent") (newPlace seed)
    (.letE (some "i") (.ref (.var "referent")) (closedBody target))

@[expose] def main (target : Bool) : Function := ⟨"main_arg", body target⟩

/-- The two installed callees have opposite administrative asymmetries.
They preserve all memory. Their arguments are supplied by the harness. -/
@[expose] def callee (administrative : Bool) : Function :=
  ⟨"arg", if administrative then seq (.val []) (.var "arg") else .var "arg"⟩

@[expose] def helpers (target : Bool) : Program := fun name =>
  if name = "f" then some (callee (!target))
  else if name = "g" then some (callee target) else none

@[expose] def program (target : Bool) : Program := fun name =>
  if name = "main" then some (main target) else helpers target name

@[expose] def startExpr : Source.Expr := callExpr "main" (.val [.poison])

@[expose] def start : Pool := PhaseScheduler.runtimePool (asThread startExpr, Sparse.empty)

/-- The bootstrap reaches the actual allocated caller operand before the
whole-expression world takes over. -/
@[expose] def BootWorld (target source : Program) : World :=
  fun t s => CallerWorld target source Eq t s ∨
    ∃ n a b, Source.Steps (Entry.Allocation.Head target) n a t (caller true) prepared ∧
      Source.Steps (Entry.Allocation.Head source) n b s (caller false) prepared

abbrev MainWorld : World := BootWorld (program true) (program false)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain
