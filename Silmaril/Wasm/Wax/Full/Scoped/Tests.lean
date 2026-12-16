module

public import Silmaril.Wasm.Wax.Full.Scoped.Thms
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
public import Silmaril.Wasm.Validation.Intrinsic.Numeric.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
meta import Silmaril.Wasm.Wax.Full.Scoped.Erase.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.ExportOrder.Defs

/-! One import, then two definitions. Function 1 writes locals 2 and 3 and calls
function 2. Function 2 either calls import 0 or returns its wide parameter. -/

@[expose] public section

namespace Silmaril.Wasm.Tests.ScopedExample

open Validation Validation.Intrinsic.Numeric Wax.Full.Scoped

def narrow : NumType := .int .i32
def wide : NumType := .int .i64
def pair : Signature := ⟨[narrow, wide], [wide]⟩
def entry : Signature := ⟨[wide, narrow], [wide]⟩
def table := [pair, entry]
def worker : Slot table := ⟨pair, ⟨⟨0⟩, rfl⟩⟩
def caller : Slot table := ⟨entry, ⟨⟨1⟩, rfl⟩⟩

def header : Header :=
  ⟨table, [⟨"host", "mix", worker⟩], [caller, worker], [⟨"run", ⟨1⟩, entry⟩]⟩

theorem ready : Ready header := Ready.ofChecks (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)

def first : Wax.Full.Scoped.Function header caller :=
  ⟨[narrow, wide],
    .set (t := narrow) ⟨⟨2⟩, rfl⟩ (.get ⟨⟨1⟩, rfl⟩) <|
    .set (t := wide) ⟨⟨3⟩, rfl⟩ (.get ⟨⟨0⟩, rfl⟩) <|
    .result (.call pair ⟨⟨2⟩, rfl⟩ (.cons (.get ⟨⟨2⟩, rfl⟩) (.cons (.get ⟨⟨3⟩, rfl⟩) .nil)))⟩

def second : Wax.Full.Scoped.Function header worker :=
  ⟨[], .result (.ite (.get ⟨⟨0⟩, rfl⟩)
    (.call pair ⟨⟨0⟩, rfl⟩ (.cons (.get ⟨⟨0⟩, rfl⟩) (.cons (.get ⟨⟨1⟩, rfl⟩) .nil)))
    (.get ⟨⟨1⟩, rfl⟩))⟩

def program : Wax.Full.Scoped.Module header :=
  ⟨ready, (Functions.cons first .nil).append (.cons second .nil)⟩

theorem code : program.compile.erase.funcs =
    [⟨⟨1⟩, [.i32, .i64],
      [.localGet ⟨1⟩, .localSet ⟨2⟩, .localGet ⟨0⟩, .localSet ⟨3⟩,
       .localGet ⟨2⟩, .localGet ⟨3⟩, .call ⟨2⟩]⟩,
     ⟨⟨0⟩, [], [.localGet ⟨0⟩, .if_ (.value .i64)
       [.localGet ⟨0⟩, .localGet ⟨1⟩, .call ⟨0⟩] [.localGet ⟨1⟩]]⟩] := rfl

example : validate? program.compile.erase = some header.interface := program.validates

-- Agreement with the compiler for the import/if program is an executable regression only.
private def checkAgainst (source : Wax.Full.Module Wax.Full.Loc) (expected : Silmaril.Wasm.Module) : Bool :=
  match Wax.Full.Decompile.RoundTrip.compileCore source with
  | .error _ => false
  | .ok w => Wax.Full.Bridge.moduleEq w expected

private def checkSquare {h} (m : Wax.Full.Scoped.Module h) :=
  checkAgainst m.erase m.compile.erase

#guard checkSquare program

abbrev workerCtx := pair.scope header.context []

-- These failures are at construction time. Keep a positive term in the same context.
example : Args workerCtx pair.params := by
  let x : Wax.Full.Scoped.Expr workerCtx [narrow] := .get ⟨⟨0⟩, rfl⟩
  let y : Wax.Full.Scoped.Expr workerCtx [wide] := .get ⟨⟨1⟩, rfl⟩
  fail_if_success exact .cons y (.cons x .nil)
  exact .cons x (.cons y .nil)

example : Local workerCtx wide := by
  fail_if_success exact ⟨⟨2⟩, rfl⟩
  exact ⟨⟨1⟩, rfl⟩

example : Intrinsic.Ref .func workerCtx.funcs pair.closed := by
  fail_if_success exact ⟨⟨1⟩, rfl⟩
  exact ⟨⟨2⟩, rfl⟩

-- Entering a block pushes its result label ahead of the function's return label.
example : Intrinsic.LabelRef (workerCtx.withLabel [.i32]) [.i64] := by
  fail_if_success exact ⟨⟨0⟩, rfl⟩
  let outer : Intrinsic.LabelRef workerCtx [.i64] := ⟨⟨0⟩, rfl⟩
  exact shift outer [[.i32]] (by decide +kernel)

example : Intrinsic.Ref .type_ (table.map Signature.closed) pair.closed :=
  extend (xs := [pair.closed]) ⟨⟨0⟩, rfl⟩ [entry.closed]

/-- A recursive call is a reference in the frozen context. No recursion in Lean. -/
def recursive : Wax.Full.Scoped.Function header worker :=
  ⟨[], .result (.call pair ⟨⟨2⟩, rfl⟩ (.cons (.get ⟨⟨0⟩, rfl⟩) (.cons (.get ⟨⟨1⟩, rfl⟩) .nil)))⟩

#guard checkSquare (h := header) ⟨ready, .cons first (.cons recursive .nil)⟩

-- A direct call can return several values with no new block-type index.
def multi : Signature := ⟨[], [wide, narrow]⟩
def multiSlot : Slot [multi] := ⟨multi, ⟨⟨0⟩, rfl⟩⟩
def multiHeader : Header := ⟨[multi], [⟨"host", "both", multiSlot⟩], [multiSlot], []⟩

def both : Wax.Full.Scoped.Module multiHeader :=
  ⟨Ready.ofChecks (by decide +kernel) (by decide +kernel) rfl .nil,
    .cons ⟨[], .result (.call multi ⟨⟨0⟩, rfl⟩ .nil)⟩ .nil⟩

#guard checkSquare both

-- Split a pair of same-target aliases around the imported function. Within a target,
-- production keeps declaration order even when lexical name order differs.
open Wax.Full.Decompile.ExportOrder

def reversed : Header :=
  { multiHeader with exports := [⟨"z", ⟨1⟩, multi⟩, ⟨"first", ⟨0⟩, multi⟩, ⟨"a", ⟨1⟩, multi⟩] }

def unordered : Wax.Full.Scoped.Module reversed :=
  ⟨Ready.ofChecks (by decide +kernel) (by decide +kernel) rfl (by decide +kernel),
    .cons ⟨[], .result (.call multi ⟨⟨0⟩, rfl⟩ .nil)⟩ .nil⟩

theorem aliasOrder : (withFieldOrderExports unordered.compile.erase).exports.map Export.name =
    ["first", "z", "a"] := rfl

theorem outOfOrder : ¬ ExportsInFieldOrder unordered.compile.erase := by decide +kernel

#guard !checkSquare unordered
#guard checkAgainst unordered.erase (withFieldOrderExports unordered.compile.erase)

-- Duplicate names cannot obtain a typed header. Separately exercise the real diagnostic
-- by erasing unvalidated declarations with the same name on two different targets.
def duplicate : Header :=
  { multiHeader with exports := [⟨"same", ⟨1⟩, multi⟩, ⟨"same", ⟨0⟩, multi⟩] }

theorem duplicateRejected : ¬ Ready duplicate :=
  fun ok => (by decide +kernel : ¬ (duplicate.sections.exports.map Export.name).Nodup) ok.distinct

private def duplicateSource : Wax.Full.Module Wax.Full.Loc :=
  let f : Wax.Full.Scoped.Function duplicate multiSlot :=
    ⟨[], .result (.call multi ⟨⟨0⟩, rfl⟩ .nil)⟩
  [typeDecl multi 0, importDecl duplicate ⟨"host", "both", multiSlot⟩ 0, f.erase 1]

#guard match Wax.Full.Decompile.RoundTrip.compileCore duplicateSource with
  | .error msg => msg.contains "There is already an export of name 'same'"
  | .ok _ => false

end Silmaril.Wasm.Tests.ScopedExample
