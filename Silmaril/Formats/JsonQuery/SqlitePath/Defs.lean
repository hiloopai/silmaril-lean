module

public import Silmaril.Formats.JsonQuery.Defs
public import Silmaril.Formats.Sqlite.JsonPath.Defs

/-!
# SQLite JSON Path Integration (`Silmaril.Formats.JsonQuery.SqlitePath`)

Integrates `Silmaril.Formats.Sqlite.JsonPath` (pinned to SQLite 3.54.1) into
`Silmaril.Formats.JsonQuery`, providing:
* Typed and RFC 8259 byte-level SQLite JSON path evaluation over `JsonWire.Ast`
  and `Json.Tree.Rfc`, keeping malformed JSON bytes (`JsonDocError`), absent
  targets (`none`), and present JSON `null` (`some (.scalar none)`) distinct.
* Step/path translations between `Sqlite.JsonPath.Path`, `JsonPathProfile.SQLite.Path`,
  `JsonPath`, RFC 6901 `JsonPointer`, and `Jq.Expr`.
* Explicit preservation of SQLite's first-match duplicate-key semantics vs.
  RFC 6901 / `JsonWire.Path` duplicate rejection vs. `jq` last-wins semantics.
-/

@[expose] public section

namespace Silmaril.Formats.JsonQuery.SqlitePath

open Silmaril.Formats
open Silmaril.Formats.JsonQuery

/-! ## Path conversions -/

/-- Convert a `JsonPathProfile.SQLite.Step` to a `Sqlite.JsonPath.Step`. -/
def ofProfileStep : JsonPathProfile.SQLite.Step → Sqlite.JsonPath.Step
  | .bareLabel name => .bareLabel name
  | .quotedLabel name => .quotedLabel name
  | .index i => .index i
  | .fromEnd d => .fromEnd d
  | .append => .append

/-- Convert a `JsonPathProfile.SQLite.Path` to a `Sqlite.JsonPath.Path`. -/
def ofProfilePath (path : JsonPathProfile.SQLite.Path) : Sqlite.JsonPath.Path :=
  path.map ofProfileStep

/-- Convert a `Sqlite.JsonPath.Step` to a `JsonPathProfile.SQLite.Step`. -/
def toProfileStep : Sqlite.JsonPath.Step → JsonPathProfile.SQLite.Step
  | .bareLabel name => .bareLabel name
  | .quotedLabel name => .quotedLabel name
  | .index i => .index i
  | .fromEnd d => .fromEnd d
  | .append => .append

/-- Convert a `Sqlite.JsonPath.Path` to a `JsonPathProfile.SQLite.Path`. -/
def toProfilePath (path : Sqlite.JsonPath.Path) : JsonPathProfile.SQLite.Path :=
  path.map toProfileStep

/-- Translate a `Sqlite.JsonPath.Step` to an RFC 6901 reference token when it is an
ordinary member or non-negative array-index step (returns `none` for `[#-d]` and `[#]`). -/
def stepToPointerToken? : Sqlite.JsonPath.Step → Option String
  | .bareLabel name | .quotedLabel name => some name
  | .index i => some (natToDecimalToken i)
  | .fromEnd _ | .append => none

/-- Translate a `Sqlite.JsonPath.Path` to an RFC 6901 `JsonPointer` when every step is an
ordinary key or non-negative array index. -/
def pathToPointer? (path : Sqlite.JsonPath.Path) : Option JsonPointer.JsonPointer :=
  JsonPointer.JsonPointer.ofTokens <$> path.mapM stepToPointerToken?

/-- Extend a `jq` filter expression by one read-admissible `Sqlite.JsonPath.Step`.
Returns `none` for `[#]` and `[#-0]`, which never match an element on read in SQLite. -/
def stepToJqExpr? (base : Jq.Expr) : Sqlite.JsonPath.Step → Option Jq.Expr
  | .bareLabel name | .quotedLabel name => some (.field base name false)
  | .index i => some (.index base (.lit (.number (.ofNat i))) false)
  | .fromEnd 0 => none
  | .fromEnd (n + 1) => some (.index base (.lit (.number (.ofInt (-Int.ofNat (n + 1))))) false)
  | .append => none

/-- Translate a read-admissible `Sqlite.JsonPath.Path` into a chained `jq` filter expression.
Returns `none` if any step is `[#]` or `[#-0]`. -/
def pathToJqExpr? (path : Sqlite.JsonPath.Path) : Option Jq.Expr :=
  path.foldlM stepToJqExpr? .identity

/-! ## Typed and byte-level SQLite JSON path evaluation -/

/-- Evaluate a `Sqlite.JsonPath.Path` directly on a `JsonWire.Ast` using SQLite's
first-match object semantics (`JsonWire.stringUnits` key encoding).
Present JSON `null` returns `some (.scalar none)`; absence returns `none`. -/
def queryOnWireAst {N : Type} (doc : JsonWire.Ast N) (path : Sqlite.JsonPath.Path) :
    Option (JsonWire.Ast N) :=
  Sqlite.JsonPath.resolveBy JsonWire.stringUnits doc path

/-- Decode RFC 8259 bytes as `JsonWire.Ast JsonWire.Decimal`, then evaluate a
`Sqlite.JsonPath.Path`. Preserves malformed JSON bytes (`JsonDocError`) separately
from absent targets (`none`) and present JSON `null` (`some (.scalar none)`). -/
def queryOnWireBytes (docBytes : Bytes) (path : Sqlite.JsonPath.Path) :
    Except JsonDocError (Option (JsonWire.Ast JsonWire.Decimal)) := do
  let doc ← parseWireBytes docBytes
  .ok (queryOnWireAst doc path)

/-- Evaluate a `Sqlite.JsonPath.Path` on `Json.Tree.Rfc` via the lossless
`treeToWireAst` / `wireAstToTree` isomorphism. -/
def queryOnRfcTree (doc : Json.Tree.Rfc) (path : Sqlite.JsonPath.Path) :
    Option Json.Tree.Rfc :=
  (queryOnWireAst (treeToWireAst doc) path).map wireAstToTree

/-- Decode RFC 8259 bytes as `Json.Tree.Rfc`, then evaluate a `Sqlite.JsonPath.Path`. -/
def queryOnRfcBytes (docBytes : Bytes) (path : Sqlite.JsonPath.Path) :
    Except JsonDocError (Option Json.Tree.Rfc) := do
  let doc ← parseRfcBytes docBytes
  .ok (queryOnRfcTree doc path)

end Silmaril.Formats.JsonQuery.SqlitePath
