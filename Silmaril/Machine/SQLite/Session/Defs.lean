module

public import Silmaril.Machine.SQLite.VirtualMachine.Writable.Defs
public import Silmaril.Machine.SQLite.Compiler.Adapter.Defs
/-! # Effect-polymorphic SQLite session skeleton

A single-threaded SQLite session, parametric in an effect monad and three
independently replaceable components: a SQL parser, a fallible AST→VDBE
compiler, and a VDBE interpreter.

Each component may carry its own state via `StateT` or operate as a pure
`Except` adapter, lifted into the session monad. The interpreter accesses
the database through typed logical store operations (`MonadStoreOps`)
carrying `TableId → Option Rows`—never paths, pages, or files. The same
interface backs onto a pure in-memory logical state (`StateT Store`) or a
VFS-backed page handler (separate interface, not in this module).

Ordinary result errors (parse failure, compile failure, VM fault) live in
`PipelineError`; terminal undefined behavior (`Explicit`, `Catastrophic`
from `Silmaril.Relational.UB`) is a separate concern. The existing narrow
parser (`NarrowParserSig`) models the unspecified / UB boundary.

Concretely supported: the read-only Shell profile (`shellSession`) composes
the existing Shell parser, shell compiler, and shell interpreter in `Id`.
Write operations use the existing `WriteProfile.step` and `Writable.exec`
through direct `Command` / VDBE submission, not through SQL parsing.

Unsupported in this skeleton: SQL write parsing, VFS backing, auth, busy
handling, VFS switching, threads. The `SessionError.unsupported` constructor
marks these explicitly.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Session

open Silmaril.Machine.SQLite.VirtualMachine.Writable (TableId Rows Store Store.set)
open Silmaril.SQLite.Relational.Compiler (ParserSig CompilerSig InterpreterSig
  PipelineError pipeline pipelineFromAST ParserRefines CompilerRefines InterpreterRefines)
open Silmaril.Machine.SQLite.Compiler.Adapter
  (shellParser shellCompiler shellInterpreter ShellCatalog ShellCode
   ShellParseError ShellInterpError)
open Silmaril.Formats.Sqlite

-- ============================================================
-- § 1. Logical store operations
-- ============================================================

/-- The typed logical operations the VM and interpreter issue through the
session monad. These are `TableId → Option Rows` operations, not page or
file operations.

This typeclass is defined for the skeleton. The first tested instantiation
(`shellSession`) uses `Id` with a fixed snapshot and does not issue store
operations. The stateful path, composing with `Writable.exec`, will
instantiate this through `StateT Store`. -/
class MonadStoreOps (m : Type → Type) where
  /-- Read the rows of a table from the logical store. -/
  readRows : TableId → m (Option Rows)
  /-- Replace the rows of a table in the logical store. -/
  writeRows : TableId → Rows → m Unit

/-- A `StateT Store` monad provides logical store operations by reading
from and writing to the threaded state. This instance works for any
inner monad, so `StateT Store (Except Fault)` and `StateT Store Id` both
acquire store operations automatically. The store carrier is the same
`Store = TableId → Option Rows` from the writable VDBE. -/
instance {m : Type → Type} [Monad m] : MonadStoreOps (StateT Store m) where
  readRows table := fun store => pure (store table, store)
  writeRows table rows := fun store => pure ((), Store.set store table rows)

-- ============================================================
-- § 2. Effect-polymorphic component signatures
-- ============================================================

/-- A parser in monad `m`. Pure parsers instantiate with `Id` via
`liftParser`. A stateful parser (e.g., one accumulating statistics)
instantiates with `StateT σ m` and can be adapted via `adaptParserState`. -/
structure MParserSig (m : Type → Type) (Text AST ParseError : Type) where
  parse : Text → m (Except ParseError AST)

/-- A compiler in monad `m`. Pure compilers instantiate with `Id` via
`liftCompiler`. -/
structure MCompilerSig (m : Type → Type) (AST Catalog Code CompileError : Type) where
  compile : Catalog → AST → m (Except CompileError Code)

/-- An interpreter in monad `m`. Pure interpreters with a fixed database
snapshot instantiate with `Id` via `liftInterpreter`. Stateful interpreters
that issue store operations instantiate with `MonadStoreOps m`. -/
structure MInterpreterSig (m : Type → Type) (Code Result InterpError : Type) where
  interpret : Code → m (Except InterpError Result)

-- ============================================================
-- § 3. Lifting pure components
-- ============================================================

/-- Lift a pure `ParserSig` into any monad. The resulting monadic parser
calls `pure` on the pure parser's result. -/
def liftParser {m : Type → Type} [Pure m] {Text AST ParseError : Type}
    (p : ParserSig Text AST ParseError) : MParserSig m Text AST ParseError where
  parse text := pure (p.parse text)

/-- Lift a pure `CompilerSig` into any monad. -/
def liftCompiler {m : Type → Type} [Pure m] {AST Catalog Code CompileError : Type}
    (c : CompilerSig AST Catalog Code CompileError) :
    MCompilerSig m AST Catalog Code CompileError where
  compile catalog ast := pure (c.compile catalog ast)

/-- Lift a pure `InterpreterSig` with a fixed database snapshot into any monad.
The snapshot is closed over; no store operations are issued. -/
def liftInterpreter {m : Type → Type} [Pure m] {Code DB Result InterpError : Type}
    (i : InterpreterSig Code DB Result InterpError) (db : DB) :
    MInterpreterSig m Code Result InterpError where
  interpret code := pure (i.interpret db code)

-- ============================================================
-- § 4. StateT adapter: component-local state
-- ============================================================

/-- Adapt a parser that carries its own state `σ` into a parser in `m`.
The state is initialized at each invocation and the final state is
discarded. This shows each component can independently manage its own
state without coupling to the session monad. -/
def adaptParserState {m : Type → Type} [Monad m] {σ Text AST ParseError : Type}
    (p : MParserSig (StateT σ m) Text AST ParseError) (init : σ) :
    MParserSig m Text AST ParseError where
  parse text := Prod.fst <$> (p.parse text).run init

/-- Adapt a compiler that carries its own state `σ`. -/
def adaptCompilerState {m : Type → Type} [Monad m] {σ AST Catalog Code CompileError : Type}
    (c : MCompilerSig (StateT σ m) AST Catalog Code CompileError) (init : σ) :
    MCompilerSig m AST Catalog Code CompileError where
  compile catalog ast := Prod.fst <$> (c.compile catalog ast).run init

-- ============================================================
-- § 5. AST-level pipeline (primitive)
-- ============================================================

/-- The monadic AST-level pipeline: compile → interpret, threading effects.
This is the effectful generalization of the pure `pipelineFromAST` from
`Silmaril.SQLite.Relational.Compiler` (#9697); in `Id` with lifted pure
components, the two are definitionally equal (proved in
`astPipeline_id_eq_pipelineFromAST`). Error type is `CompileError ⊕
InterpError`, matching the pure contract. -/
def astPipeline {m : Type → Type} [Monad m]
    {AST Catalog Code Result CompileError InterpError : Type}
    (compiler : MCompilerSig m AST Catalog Code CompileError)
    (interpreter : MInterpreterSig m Code Result InterpError)
    (catalog : Catalog) (ast : AST) :
    m (Except (CompileError ⊕ InterpError) Result) :=
  compiler.compile catalog ast >>= fun
    | .error e => pure (.error (.inl e))
    | .ok code =>
      interpreter.interpret code >>= fun
        | .error e => pure (.error (.inr e))
        | .ok result => pure (.ok result)

-- ============================================================
-- § 6. Text-level pipeline (delegates to astPipeline)
-- ============================================================

/-- Monadic text-level pipeline: parse, then delegate to `astPipeline`,
lifting compile/interpret errors into `PipelineError`. This mirrors the
pure `pipeline` which delegates to `pipelineFromAST`.

In `Id` with lifted pure components, this computes the same result as the
pure `pipeline` from `Silmaril.SQLite.Relational.Compiler` (proved in
`mpipeline_id_eq_pipeline`). -/
def mpipeline {m : Type → Type} [Monad m]
    {Text AST Catalog Code Result ParseError CompileError InterpError : Type}
    (parser : MParserSig m Text AST ParseError)
    (compiler : MCompilerSig m AST Catalog Code CompileError)
    (interpreter : MInterpreterSig m Code Result InterpError)
    (catalog : Catalog) (text : Text) :
    m (Except (PipelineError ParseError CompileError InterpError) Result) :=
  parser.parse text >>= fun
    | .error e => pure (.error (.parse e))
    | .ok ast =>
      astPipeline compiler interpreter catalog ast >>= fun
        | .ok result => pure (.ok result)
        | .error (.inl e) => pure (.error (.compile e))
        | .error (.inr e) => pure (.error (.interpret e))

-- ============================================================
-- § 7. Session configuration
-- ============================================================

/-- A session configuration bundles effect-polymorphic components with a
catalog. The monad `m` carries the database state and any component effects.

The same configuration can be used with different monads by lifting all
components. Each component can independently use `StateT` for its own
state, as shown by `adaptParserState` and `adaptCompilerState`. -/
structure SessionConfig (m : Type → Type)
    (Text AST Catalog Code Result ParseError CompileError InterpError : Type) where
  parser : MParserSig m Text AST ParseError
  compiler : MCompilerSig m AST Catalog Code CompileError
  interpreter : MInterpreterSig m Code Result InterpError
  catalog : Catalog

/-- Execute a text query through the full pipeline. -/
def SessionConfig.executeText {m : Type → Type} [Monad m]
    {Text AST Catalog Code Result PE CE IE : Type}
    (cfg : SessionConfig m Text AST Catalog Code Result PE CE IE) (text : Text) :
    m (Except (PipelineError PE CE IE) Result) :=
  mpipeline cfg.parser cfg.compiler cfg.interpreter cfg.catalog text

/-- Execute a pre-parsed AST, skipping the parser. Returns the same
`CompileError ⊕ InterpError` sum as the pure `pipelineFromAST`. -/
def SessionConfig.executeAST {m : Type → Type} [Monad m]
    {Text AST Catalog Code Result PE CE IE : Type}
    (cfg : SessionConfig m Text AST Catalog Code Result PE CE IE) (ast : AST) :
    m (Except (CE ⊕ IE) Result) :=
  astPipeline cfg.compiler cfg.interpreter cfg.catalog ast

-- ============================================================
-- § 8. Session-level error separation
-- ============================================================

/-- Ordinary result errors from the session. Terminal undefined behavior
(from `Silmaril.Relational.UB.Explicit` and `Catastrophic`) is intentionally
a separate type, not mixed into result errors. This follows the design of
`HostRequest.explicit` and `HostRequest.catastrophic` in the relational
fragment. -/
inductive SessionError (ParseError CompileError InterpError : Type) where
  | pipeline (error : PipelineError ParseError CompileError InterpError)
  | unsupported (feature : String)

-- ============================================================
-- § 9. Concrete Shell read-only session
-- ============================================================

/-- The concrete Shell read-only session: Shell.parse? as parser, the
infallible shell compiler, and the shell interpreter over a fixed table.
Instantiated in `Id` (no monadic effects).

Write operations are explicitly unsupported in this profile. The existing
`WriteProfile.step` and `Writable.exec` provide writes through direct
`Command` / VDBE program submission, not through SQL parsing.

This is the same composition as the pure `pipeline shellParser shellCompiler
shellInterpreter () table`, but wrapped in the session skeleton. The
agreement is proved in `shellSession_eq_pipeline`. -/
def shellSession (table : Vdbe.Table) :
    SessionConfig Id String Shell.Query ShellCatalog ShellCode Shell.Result
      ShellParseError PEmpty ShellInterpError where
  parser := liftParser shellParser
  compiler := liftCompiler shellCompiler
  interpreter := liftInterpreter shellInterpreter table
  catalog := ()

-- ============================================================
-- § 10. Monadic component refinement
-- ============================================================

/-- A monadic parser refines another if they produce the same monadic
value at every input. For `Id`-lifted pure parsers, this reduces to
the pure `ParserRefines`. -/
def MParserRefines {m : Type → Type}
    {Text AST ParseError : Type}
    (impl spec : MParserSig m Text AST ParseError) : Prop :=
  ∀ text, impl.parse text = spec.parse text

/-- A monadic compiler refines another at a fixed catalog. -/
def MCompilerRefines {m : Type → Type}
    {AST Catalog Code CompileError : Type}
    (catalog : Catalog)
    (impl spec : MCompilerSig m AST Catalog Code CompileError) : Prop :=
  ∀ ast, impl.compile catalog ast = spec.compile catalog ast

/-- A monadic interpreter refines another. -/
def MInterpreterRefines {m : Type → Type}
    {Code Result InterpError : Type}
    (impl spec : MInterpreterSig m Code Result InterpError) : Prop :=
  ∀ code, impl.interpret code = spec.interpret code

end Silmaril.Machine.SQLite.Session
