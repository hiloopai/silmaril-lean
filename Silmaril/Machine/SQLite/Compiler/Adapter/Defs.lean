module

public import Silmaril.Semantics.SQLite.Relational.Compiler.Defs
public import Silmaril.Formats.Sqlite.Shell.Defs

/-!
# Concrete pure adapter: Shell SELECT queries on a fixed sample table

The existing `Silmaril.Formats.Sqlite.Shell` module provides a fixed-table
read-only SELECT profile over `sample(id INTEGER PRIMARY KEY, amount INTEGER
NOT NULL) STRICT`. This adapter wraps the shell parser (`Shell.parse?`),
compiler (query → VDBE scan/seek program), and interpreter (`Vdbe.run`) as
pure `ParserSig`, `CompilerSig`, and `InterpreterSig` instances.

All three components are pure and stateless—no state-mutating writes, no
multi-table joins. The session task will lift these into effect-polymorphic
composition with VM/storage/session lifecycle.

The adapter also defines an independent relational evaluation for soundness
specification, and narrow-parser instances demonstrating the error-vs-UB
distinction.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Compiler.Adapter

open Silmaril.Formats.Sqlite
open Silmaril.SQLite.Relational.Compiler

-- ============================================================
-- § 1. Concrete types
-- ============================================================

/-- The shell parser produces an optional Query. We adapt `none` as a parse
error since the shell has one fixed table. -/
inductive ShellParseError where
  | unrecognized
  deriving DecidableEq, Repr

/-- The compiler's "catalog" is Unit: there is exactly one table. -/
abbrev ShellCatalog := Unit

/-- The compiler's output: a VDBE program together with the query metadata
needed to interpret the result rows. -/
structure ShellCode where
  program : Vdbe.Program
  query : Shell.Query

/-- Compilation cannot fail in this profile: the parse result always gives
a valid program. We use `PEmpty` as the error type. -/
abbrev ShellCompileError := PEmpty

/-- Interpretation errors from the VDBE run. -/
inductive ShellInterpError where
  | vmDidNotHalt
  | vmReturnedError
  | unexpectedRowShape
  deriving DecidableEq, Repr

-- ============================================================
-- § 2. Component instances
-- ============================================================

/-- The shell parser adapter. -/
def shellParser : ParserSig String Shell.Query ShellParseError where
  parse text := match Shell.parse? text with
    | some query => .ok query
    | none => .error .unrecognized

/-- The shell compiler adapter. The fixed-table profile always succeeds. -/
def shellCompiler : CompilerSig Shell.Query ShellCatalog ShellCode PEmpty where
  compile _ query :=
    .ok ⟨query.key.map Shell.seek |>.getD Shell.scan, query⟩

/-- The shell interpreter adapter. The database is a VDBE table. -/
def shellInterpreter : InterpreterSig ShellCode Vdbe.Table Shell.Result ShellInterpError where
  interpret table code :=
    let database : Vdbe.Database := fun db root =>
      if db == 0 && root == 2 then some table else none
    let runResult := Vdbe.run database code.program (7 + 4 * table.entries.length) .initial
    match runResult with
    | .halted final =>
      if final.halted != some 0 then .error .vmReturnedError
      else
        let ordered := if code.query.descending then final.rows.reverse else final.rows
        let rows := (ordered.drop code.query.offset).take
          (code.query.limit.getD ordered.length)
        match rows.mapM fun row =>
          match row with
          | [.integer id, .integer amount] =>
            some (code.query.columns.map fun column => match column with
              | .id => id.toInt
              | .amount => amount.toInt)
          | _ => none with
        | some rows => .ok ⟨code.query.columns.map Shell.Column.name, rows⟩
        | none => .error .unexpectedRowShape
    | .exhausted _ => .error .vmDidNotHalt
    | .fault _ _ => .error .vmDidNotHalt

-- ============================================================
-- § 3. Relational specification
-- ============================================================

/-- The relational evaluation of a point read: given a table and a query key,
return the matching row's projected columns. -/
def relationalEval (table : Vdbe.Table) (query : Shell.Query) : Shell.Result :=
  let entries := table.entries.mergeSort fun a b => decide (a.1 ≤ b.1)
  let matched := match query.key with
    | none => entries
    | some key => entries.filter fun e => e.1 = key.toInt
  let ordered := if query.descending then matched.reverse else matched
  let subset := (ordered.drop query.offset).take (query.limit.getD ordered.length)
  let rows := subset.filterMap fun entry =>
    match entry.2 with
    | [.integer id, .integer amount] =>
      some (query.columns.map fun column => match column with
        | .id => id.toInt
        | .amount => amount.toInt)
    | _ => none
  ⟨query.columns.map Shell.Column.name, rows⟩

/-- The relational specification: a `QueryRel` that maps (table, sql-text)
to `Shell.Result` via parsing and relational evaluation. -/
def shellSpec : Silmaril.Relational.QueryRel Vdbe.Table String Shell.Result :=
  fun table text result =>
    ∃ query, Shell.parse? text = some query ∧ relationalEval table query = result

-- ============================================================
-- § 4. Narrow parser adapter
-- ============================================================

/-- The shell parser as a narrow parser (returning `none` for unrecognized SQL).
Demonstrates that `none` from the narrow parser is an unspecified form in the
abstract interpretation, not a real syntax error as UB. -/
def shellNarrowParser : NarrowParserSig String Shell.Query where
  parse? := Shell.parse?

/-- A still-narrower parser that only accepts `SELECT * FROM sample`. -/
def scanOnlyParser : NarrowParserSig String Shell.Query where
  parse? text :=
    match Shell.parse? text with
    | some query =>
      match query.key, query.columns, query.limit, query.offset, query.descending with
      | none, [.id, .amount], none, 0, false => some query
      | _, _, _, _, _ => none
    | none => none

end Silmaril.Machine.SQLite.Compiler.Adapter
