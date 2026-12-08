module

public import Silmaril.Machine.SQLite.Compiler.Adapter.Defs
public import Silmaril.Semantics.Relational.ParseCompose.Defs

/-!
# Concrete parse composition: Shell SELECT queries as byte-level statements

Demonstrates the parse composition framework on the existing shell adapter.
The shell narrow parser (`Shell.parse?`) is lifted to a `StmtParser` and
composed with the relational evaluation to produce explicit and catastrophic
queries.

This is a smoke test: the shell adapter operates on `String`, not `ByteArray`,
showing that the generic `I` parameter accommodates both. The shell parser
has `E = PEmpty`, so its success-only and error-preserving compositions
coincide: there are no errors to preserve or drop.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Compiler.ParseCompose

open Silmaril.Formats.Sqlite
open Silmaril.SQLite.Relational.Compiler
open Silmaril.Relational.ParseCompose
open Silmaril.Relational.UB

-- ============================================================
-- § 1. Shell statement parser
-- ============================================================

/-- The shell parser lifted to a `StmtParser`. Inputs outside the shell
parser's profile are classified as UB (following the `NarrowParserSig`
convention: `none` = unspecified). -/
def shellStmtParser : StmtParser String Shell.Query PEmpty :=
  StmtParser.ofNarrow Adapter.shellNarrowParser

/-- The scan-only parser lifted to a `StmtParser` with an explicit
miss/UB distinction: inputs in the full shell parser's domain but outside
the scan-only profile are misses; inputs outside the full parser's domain
are UB. -/
def scanOnlyStmtParser : StmtParser String Shell.Query PEmpty :=
  StmtParser.ofNarrowWithDomain Adapter.scanOnlyParser
    (fun text => (Adapter.shellNarrowParser.parse? text).isSome)

-- ============================================================
-- § 2. Relational evaluation as a set function
-- ============================================================

/-- The relational evaluation wrapped as a result-set function:
given a table and a query, the set of possible results is the
singleton containing the relational evaluation. -/
def shellEvalSet (table : Vdbe.Table) (query : Shell.Query) : Set Shell.Result :=
  {Adapter.relationalEval table query}

-- ============================================================
-- § 3. Composed queries
-- ============================================================

/-- The shell parser composed with relational evaluation as an explicit
query. Unrecognized inputs produce UB with the input text as reason. -/
def shellExplicitQuery :
    ExplicitQuery Vdbe.Table String Shell.Result (PLift String) :=
  shellStmtParser.toExplicitQuery
    shellEvalSet
    (fun reason => ⟨reason⟩)

/-- The shell parser composed with relational evaluation as a catastrophic
query. -/
def shellCatastrophicQuery :
    CatastrophicQuery Vdbe.Table String Shell.Result :=
  shellStmtParser.toCatastrophicQuery shellEvalSet

end Silmaril.Machine.SQLite.Compiler.ParseCompose
