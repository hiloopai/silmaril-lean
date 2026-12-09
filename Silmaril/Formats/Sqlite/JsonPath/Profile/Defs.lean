module

public import Silmaril.Formats.Sqlite.JsonPath.Defs
public import Silmaril.Formats.JsonPathProfile.Thms

/-! # Bridge between `Sqlite.JsonPath` and `JsonPathProfile`

`Silmaril.Formats.JsonPathProfile` is an AST-level singular-read profile over
`JsonWire.Ast N` (not a full RFC 9535 parser or evaluator). This module defines
the exact AST isomorphism between `Sqlite.JsonPath.Step` and
`JsonPathProfile.SQLite.Step` and lifts `Sqlite.JsonPath.resolveBy` directly
onto `JsonWire.Ast N` via `JsonWire.stringUnits`.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.JsonPath.Profile

open Silmaril.Formats Silmaril.Formats.Sqlite.JsonPath

/-- Convert a `Sqlite.JsonPath.Step` to `JsonPathProfile.SQLite.Step`. -/
def toProfileStep : Step → JsonPathProfile.SQLite.Step
  | .bareLabel name => .bareLabel name
  | .quotedLabel name => .quotedLabel name
  | .index i => .index i
  | .fromEnd d => .fromEnd d
  | .append => .append

/-- Convert a `JsonPathProfile.SQLite.Step` back to `Sqlite.JsonPath.Step`. -/
def ofProfileStep : JsonPathProfile.SQLite.Step → Step
  | .bareLabel name => .bareLabel name
  | .quotedLabel name => .quotedLabel name
  | .index i => .index i
  | .fromEnd d => .fromEnd d
  | .append => .append

/-- Convert a `Sqlite.JsonPath.Path` to `JsonPathProfile.SQLite.Path`. -/
def toProfilePath (path : Path) : JsonPathProfile.SQLite.Path :=
  path.map toProfileStep

/-- Convert a `JsonPathProfile.SQLite.Path` back to `Sqlite.JsonPath.Path`. -/
def ofProfilePath (path : JsonPathProfile.SQLite.Path) : Path :=
  path.map ofProfileStep

/-- Embed a `JsonPathProfile.ReadStep` into `Sqlite.JsonPath.Step`
(choosing `quotedLabel` for keys, matching `JsonPathProfile.SQLite.ofReadStep`). -/
def ofReadStep (step : JsonPathProfile.ReadStep) : Step :=
  ofProfileStep (JsonPathProfile.SQLite.ofReadStep step)

/-- Embed a `JsonPathProfile.ReadPath` into `Sqlite.JsonPath.Path`. -/
def ofReadPath (path : JsonPathProfile.ReadPath) : Path :=
  path.map ofReadStep

/-- Resolve a `Sqlite.JsonPath.Path` directly on `JsonWire.Ast N` using
SQLite's first-match object lookup on UTF-16 `JsonWire.stringUnits`. -/
def resolveWire {N : Type} (root : JsonWire.Ast N) (path : Path) :
    Option (JsonWire.Ast N) :=
  resolveBy JsonWire.stringUnits root path

end Silmaril.Formats.Sqlite.JsonPath.Profile
