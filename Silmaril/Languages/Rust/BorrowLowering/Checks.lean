module

import Silmaril.Languages.Rust.BorrowLowering.Lower
import Silmaril.Languages.Rust.Syntax.Fixtures
meta import Silmaril.Languages.Rust.BorrowLowering.Lower
meta import Silmaril.Languages.Rust.Syntax.Fixtures

namespace Silmaril.Languages.Rust.BorrowLowering

open Silmaril.Semantics.Rust

private def treeRun (block : Block) :
    Except Error (Except TreeBorrows.Fault (UInt8 × List TreeBorrows.Observation)) := do
  let source ← lower [] block
  return source.val.checkTree.map fun replay => (replay.val.1.value, replay.val.2)

private def stackedRun (block : Block) :
    Except Error (List StackedBorrows.Observation × Except StackedBorrows.Fault StackedBorrows.State) := do
  let source ← lower [] block
  let actions ← toStacked source
  return StackedBorrows.run source.val.stackedInitial actions.val

#guard match treeRun Fixtures.borrowWriteRead with
  | .ok (.ok (value, trace)) => value == 1 && trace == [.retagged [1], .written, .read 1]
  | _ => false

#guard (lower [] Fixtures.borrowWriteRead).toOption.map
    (fun source => source.val.actions.map LocatedAction.span) ==
  some [⟨25, 31⟩, ⟨33, 39⟩, ⟨41, 43⟩]

#guard match stackedRun Fixtures.borrowWriteRead with
  | .error error => error == ⟨.unsupportedStackedAction, ⟨41, 43⟩⟩
  | .ok _ => false

private def withoutTail (block : Block) : Block :=
  .mk block.span block.stmts none

#guard match stackedRun (withoutTail Fixtures.borrowWriteRead) with
  | .ok (trace, .ok state) => trace == [.retagged 1, .wrote] && state.value == 1
  | _ => false

-- The remaining examples assemble ASTs from fixture pieces. New nodes use synthetic spans.
private def synthetic : Span := ⟨0, 0⟩

private def ident (name : String) : Ident := ⟨synthetic, name, false⟩

private def path (name : String) : Expr := .path synthetic (ident name) []

private def rebind (name : String) (init : Expr) : Stmt :=
  .letBind synthetic ⟨synthetic, ident name, .immutable⟩ none init

private def initialStatements : List Stmt := Fixtures.borrowWriteRead.stmts.take 2

private def write (lhs rhs : Expr) : Stmt := .exprSemi synthetic (.assign synthetic lhs rhs)

private def byte (digits : String) : Expr := .natLit synthetic digits

private def u8Ty : Ty := .path synthetic (ident "u8") []

private def rootWriteRead : Block :=
  .mk synthetic
    [.letBind synthetic ⟨synthetic, ident "cell", .mutable⟩ (some u8Ty) (byte "5"),
      .exprSemi synthetic (path "cell"), write (path "cell") (byte "7")]
    (some (.unit synthetic))

#guard match treeRun rootWriteRead with
  | .ok (.ok (value, trace)) => value == 7 && trace == [.read 5, .written]
  | _ => false

private def writeParent : Stmt := write Fixtures.readDeref (byte "9")

private def writeChild : Stmt := write (.deref synthetic (path "q")) (byte "7")

private def nested (writes : List Stmt) : Block :=
  .mk synthetic (initialStatements ++ [rebind "q" Fixtures.mutableBorrow] ++ writes) none

#guard match treeRun (nested [writeChild, writeParent]) with
  | .ok (.ok (value, trace)) =>
    value == 9 && trace == [.retagged [1], .retagged [1, 2], .written, .written]
  | _ => false

#guard match stackedRun (nested [writeChild, writeParent]) with
  | .ok (trace, .ok state) =>
    trace == [.retagged 1, .retagged 2, .wrote, .wrote] && state.value == 9
  | _ => false

#guard match treeRun (nested [writeParent, writeChild]) with
  | .ok (.error fault) => fault == .permissionDenied [1, 2] .disabled
  | _ => false

-- The Stacked projection still supplied an admission certificate, before replay faulted.
#guard match stackedRun (nested [writeParent, writeChild]) with
  | .ok (trace, .error fault) =>
    trace == [.retagged 1, .retagged 2, .wrote] && fault == .noGrantingItem 2
  | _ => false

private def siblingWrite : Block :=
  .mk synthetic (initialStatements ++ [rebind "q" (.borrow synthetic .mutable Fixtures.readLocal),
    writeParent]) none

#guard match treeRun siblingWrite with
  | .ok (.ok (value, trace)) =>
    value == 9 && trace == [.retagged [1], .retagged [2], .written]
  | _ => false

#guard match stackedRun siblingWrite with
  | .ok (trace, .error fault) => trace == [.retagged 1, .retagged 2] && fault == .noGrantingItem 1
  | _ => false

private def afterPrefix (stmt : Stmt) : Block := .mk synthetic (initialStatements ++ [stmt]) none

private def lowerError (items : List FnItem) (block : Block) : Option Error :=
  match lower items block with
  | .ok _ => none
  | .error error => some error

private def lowerErrorKind (items : List FnItem) (block : Block) : Option ErrorKind :=
  (lowerError items block).map Error.kind

#guard lowerError [] (afterPrefix (rebind "q" Fixtures.sharedBorrow)) ==
  some ⟨.unsupportedBorrow, Fixtures.sharedBorrow.span⟩

#guard lowerErrorKind [] (afterPrefix writeChild) == some .unknownLocal
#guard lowerErrorKind [] (afterPrefix (rebind "p" Fixtures.mutableBorrow)) == some .duplicateLocal
#guard lowerErrorKind [] (afterPrefix (write Fixtures.readDeref (byte "256"))) ==
  some .invalidByteLiteral

private def call (name : String) (types : List Ty) (args : List Expr) : Expr :=
  .call synthetic (.paren synthetic (.path synthetic (ident name) types)) args

private def store (rhs : Expr) : Block := afterPrefix (write Fixtures.readDeref rhs)

private def renamedIdentity : FnItem := { Fixtures.genericIdentity with name := ident "echo" }

private def genericActions : Except Error (List StackedBorrows.Action) := do
  let source ← lower [renamedIdentity] (store (call "echo" [u8Ty] [byte "255"]))
  let actions ← toStacked source
  return actions.val

#guard genericActions.toOption == some [.retag 0, .write 1 255]

private def identityItems : List FnItem := [Fixtures.genericIdentity]

#guard lowerErrorKind identityItems (store (call "id" [] [byte "1"])) ==
  some .expectedByteTypeArgument
#guard lowerErrorKind identityItems (store (call "id" [.path synthetic (ident "u16") []]
    [byte "1"])) == some .expectedByteTypeArgument
#guard lowerErrorKind identityItems (store (call "id" [.path synthetic ⟨synthetic, "u8", true⟩ []]
    [byte "1"])) == some .expectedByteTypeArgument
#guard lowerErrorKind identityItems (store Fixtures.explicitInstantiation) ==
  some .expectedByteTypeArgument
#guard lowerErrorKind identityItems (store (call "id" [u8Ty, u8Ty] [byte "1"])) ==
  some .expectedByteTypeArgument
#guard lowerErrorKind identityItems (store (call "id" [u8Ty] [])) == some .expectedOneArgument
#guard lowerErrorKind identityItems (store (call "id" [u8Ty] [Fixtures.readDeref])) ==
  some .expectedByte
#guard lowerErrorKind [] (store Fixtures.readLocal) == some .expectedByte

private def nonIdentity : FnItem :=
  { Fixtures.genericIdentity with body := .mk synthetic [] (some (byte "1")) }

#guard lowerErrorKind [nonIdentity] (store (call "id" [u8Ty] [byte "1"])) == some .invalidIdentity
#guard lowerErrorKind [] (store (call "id" [u8Ty] [byte "1"])) == some .unknownFunction
#guard lowerErrorKind (identityItems ++ identityItems) (store (call "id" [u8Ty] [byte "1"])) ==
  some .ambiguousFunction
#guard lowerErrorKind identityItems (.mk synthetic (initialStatements ++
    [rebind "id" Fixtures.mutableBorrow,
     write Fixtures.readDeref (call "id" [u8Ty] [byte "1"])]) none) ==
  some .expectedIdentityCall

end Silmaril.Languages.Rust.BorrowLowering
