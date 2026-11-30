module

import Silmaril.Languages.Rust.BorrowLowering.Lower
import Silmaril.Languages.Rust.Frontend.Defs
import Silmaril.Languages.Rust.Syntax.Fixtures
meta import Silmaril.Languages.Rust.BorrowLowering.Lower
meta import Silmaril.Languages.Rust.Frontend.Defs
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

#guard lowerError [] (afterPrefix (.externBlock []
    ⟨⟨10, 26⟩, ⟨10, 16⟩, ⟨17, 23⟩, none, ⟨24, 25⟩, ⟨25, 26⟩, [], []⟩)) ==
  some ⟨.unsupportedStatement, ⟨10, 26⟩⟩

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

private def rooted (name : String) : SourcePath Ty :=
  ⟨⟨10, 16⟩, some ⟨10, 12⟩, ⟨.ident ⟨⟨12, 16⟩, name, false⟩, none⟩, []⟩

private def selfPath : Expr :=
  .sourcePath ⟨⟨10, 14⟩, none, ⟨.keyword ⟨10, 14⟩ .self, none⟩, []⟩

#guard lowerError [] (afterPrefix (write (.sourcePath (rooted "cell")) (byte "1"))) ==
  some ⟨.unsupportedPath, ⟨10, 16⟩⟩
#guard lowerError [] (store selfPath) == some ⟨.unsupportedPath, ⟨10, 14⟩⟩
#guard lowerError [] (afterPrefix (.exprSemi synthetic (.deref synthetic selfPath))) ==
  some ⟨.unsupportedPath, ⟨10, 14⟩⟩
#guard lowerError identityItems (store (.call synthetic (.sourcePath (rooted "echo")) [byte "1"])) ==
  some ⟨.unsupportedPath, ⟨10, 16⟩⟩
#guard lowerError identityItems (store (call "id" [.sourcePath (rooted "u8")] [byte "1"])) ==
  some ⟨.expectedByteTypeArgument, ⟨10, 16⟩⟩

private def sourcePlan (source : String) : Option (Except Error Plan) := do
  let file ← (Frontend.parseFile source).toOption
  let entry ← file.items.getLast?
  return (lower file.items entry.body).map Subtype.val

private def sourceDiagnostic (source : String) : Option Error :=
  match sourcePlan source with
  | some (.error error) => some error
  | _ => none

private def sourceError (source : String) : Option ErrorKind :=
  (sourceDiagnostic source).map Error.kind

#guard (["let _ = 0;", "let C(Some(x), _) = 0;"] : List String).all fun stmt =>
  let beforeStmt := "fn f(){let mut cell=0;"
  let start := beforeStmt.utf8ByteSize
  sourceDiagnostic (beforeStmt ++ stmt ++ "}") ==
    some ⟨.unsupportedStatement, ⟨start, start + stmt.utf8ByteSize⟩⟩ &&
  sourceDiagnostic ("fn f(){" ++ stmt ++ "}") == some ⟨.expectedCell, ⟨7, 7 + stmt.utf8ByteSize⟩⟩

#guard ([
    ("fn f(){let mut cell=0;let p=&raw mut cell;}", ⟨28, 41⟩),
    ("fn f(){let mut cell=0;&raw const cell}", ⟨22, 37⟩),
    ("fn f(){let mut cell=0;cell = &raw const 1;}", ⟨29, 41⟩),
    ("fn f(){let mut cell=0;*(&raw mut cell);}", ⟨24, 37⟩),
    ("fn f(){let mut cell=0;cell = (&raw const cell)(1);}", ⟨30, 45⟩)] : List (String × Span)).all
    fun (source, span) => sourceDiagnostic source == some ⟨.unsupportedBorrow, span⟩

#guard (["0b1", "0o7", "0xF", "1e2"] : List String).all fun spelling =>
  sourceDiagnostic ("fn f(){let mut cell=" ++ spelling ++ ";}") ==
    some ⟨.unsupportedNumericLiteral, ⟨20, 20 + spelling.utf8ByteSize⟩⟩

#guard ([("fn f(){let mut cell=0;cell=(1e2);}", ⟨28, 31⟩),
    ("fn f(){let mut cell=0;0b1}", ⟨22, 25⟩),
    ("fn f(){let mut cell=0;*0o7;}", ⟨23, 26⟩),
    ("fn f(){let mut cell=0;cell=0b1(2);}", ⟨27, 30⟩)] : List (String × Span)).all
    fun (source, span) => sourceDiagnostic source == some ⟨.unsupportedNumericLiteral, span⟩

#guard sourceDiagnostic "fn f(){let mut cell=1_2;}" =
  some ⟨.invalidByteLiteral, ⟨20, 23⟩⟩

#guard (["loop {}", "'r#λ: loop {}", "break 'missing 1", "continue 'missing",
    "while p {}", "while let Some(x) = y {}", "for x in r#in {}",
    "for _ in xs {}", "for mut x in xs {}", "for C(Some(x), _) in xs {}",
    "break", "break 1", "continue"] : List String).all
    fun expr =>
      sourceDiagnostic ("fn f(){let mut cell=0;" ++ expr ++ "}") ==
        some ⟨.unsupportedControlFlow, ⟨22, 22 + expr.utf8ByteSize⟩⟩

#guard match sourcePlan "fn id<T>(x: T) -> T { x } fn test() { let mut cell: u8 = id::<u8>(1); }" with
  | some (.ok plan) => plan.initial == 1 && plan.actions.isEmpty
  | _ => false

#guard (sourcePlan "struct S<T> {} fn test() { let mut cell = 1; }").isNone

#guard ["(u8)", "(u8,)", "[u8]", "[u8; 1]", "*const u8", "*mut u8", "<T as Tr>::Byte"].all fun ty =>
  sourceError ("fn test() { let mut cell: " ++ ty ++ " = 1; }") == some .expectedCell &&
  sourceError ("fn id<T>(x: T) -> T { x } fn test() { let mut cell = id::<" ++ ty ++ ">(1); }") ==
    some .expectedByteTypeArgument

#guard sourceError "fn id<T>(x: (T)) -> T { x } fn test() { let mut cell = id::<u8>(1); }" ==
  some .invalidIdentity

#guard sourceError "fn id<T>(x: T) -> (T) { x } fn test() { let mut cell = id::<u8>(1); }" ==
  some .invalidIdentity

#guard sourceError "fn test() { let mut cell = 1; let p: *mut u8 = &mut cell; }" ==
  some .unsupportedStatement

#guard ["<T>::cell = 2;", "*<T>::p = 2;", "cell = <T>::VALUE;", "cell = (<T as Tr>::id)(2);"].all
  fun stmt => sourceError ("fn test() { let mut cell = 1; " ++ stmt ++ " }") == some .unsupportedPath

end Silmaril.Languages.Rust.BorrowLowering
