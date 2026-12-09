module

public import Silmaril.Formats.Sqlite.Jsonb.Json5.Defs
import Silmaril.Proofs.Formats.Sqlite.Jsonb.Json5

/-! # Feature-gated JSON5-to-RFC normalization theorems for SQLite JSONB

Proves that `toJsonTreeJson5` / `toJsonTreeWith? .normalizeJson5` is a strict,
conservative extension of the RFC projection `Silmaril.Formats.Sqlite.Jsonb.Json.toJsonTree?`,
and explicitly proves rejection of unrepresentable/non-RFC SQLite JSON5 outputs
(`INT5` `≥ 2^64` overflow, leading-zero `FLOAT5`, non-hex `TEXT5` `\xZZ`, and `\0<digit>`).
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Jsonb.Json5

open Silmaril.Formats
open Silmaril.Formats.Sqlite.Jsonb
open Silmaril.Formats.Sqlite.Jsonb.Json
open Silmaril.Formats.Json (Decimal Units Tree)

/-- `toJsonTreeWith? .strictRfc` is definitionally `Json.toJsonTree?`. -/
theorem toJsonTreeWith?_strictRfc (node : Node) :
    toJsonTreeWith? .strictRfc node = toJsonTree? node := rfl

/-- Conservative extension on text payloads: `textToUnitsJson5` agrees with
`Json.textToUnits?` on all RFC text payloads (`TEXT`, `TEXTJ`, `TEXTRAW`). -/
theorem textToUnitsJson5_extends_strict {kind : TextKind} {p : Bytes} {u : Units}
    (h : textToUnits? kind p = some u) :
    textToUnitsJson5 kind p = .ok u :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json5.textToUnitsJson5_extends_strict h

/-- Conservative extension on the RFC subset: every `Node` accepted by the strict
projection `Json.toJsonTree?` normalizes to the exact same `Tree.Rfc`. -/
theorem toJsonTreeJson5_extends_strict {node : Node} {t : Tree.Rfc}
    (h : toJsonTree? node = some t) :
    toJsonTreeJson5 node = .ok t :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json5.toJsonTreeJson5_extends_strict h

/-- Option-form conservative extension: `toJsonTreeJson5?` agrees with `Json.toJsonTree?`
on all RFC-compatible nodes. -/
theorem toJsonTreeJson5?_extends_strict {node : Node} {t : Tree.Rfc}
    (h : toJsonTree? node = some t) :
    toJsonTreeJson5? node = some t :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json5.toJsonTreeJson5?_extends_strict h

/-- `toJsonTreeJson5` is a left-inverse of `Json.ofJsonTree` on all `Tree.Rfc`. -/
theorem toJsonTreeJson5_ofJsonTree (t : Tree.Rfc) :
    toJsonTreeJson5 (ofJsonTree t) = .ok t :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json5.toJsonTreeJson5_ofJsonTree t

/-- `toJsonTreeJson5` strictly extends `Json.toJsonTree?` (witnessed by `0x1a`). -/
theorem toJsonTreeJson5_strictly_extends :
    ∃ (n : Node) (t : Tree.Rfc), toJsonTree? n = none ∧ toJsonTreeJson5 n = .ok t :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json5.toJsonTreeJson5_strictly_extends

/-- `JSONB_INT5` magnitude `≥ 2^64` (`0x10000000000000000`) is explicitly rejected
with `NormalizeError.int5Overflow` rather than emitting SQLite's `9.0e999` sentinel. -/
theorem int5Overflow_rejected :
    let payload := Bytes.ofList [0x30, 0x78, 0x31, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30,
                                 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30]
    parseInt5Decimal payload = .error (.int5Overflow payload) :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json5.int5Overflow_rejected

/-- Leading-zero `JSONB_FLOAT5` (`"00.5"`, for which SQLite emits non-RFC `"00.5"`)
is explicitly rejected with `NormalizeError.nonRfcFloat5`. -/
theorem nonRfcFloat5_rejected :
    let payload := Bytes.ofList [0x30, 0x30, 0x2e, 0x35]
    parseFloat5Decimal payload = .error (.nonRfcFloat5 payload) :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json5.nonRfcFloat5_rejected

/-- Non-hex `JSONB_TEXT5` `\xZZ` (SQLite 3.54.1 quirk: passes `json_valid(_, 8)`
while emitting invalid RFC JSON `"\u00ZZ"`) is explicitly rejected. -/
theorem invalidText5Hex_rejected :
    let payload := Bytes.ofList [0x5c, 0x78, 0x5a, 0x5a]
    decodeText5Units payload = .error (.invalidText5Escape payload) :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json5.invalidText5Hex_rejected

/-- `JSONB_TEXT5` `\0` followed by an ASCII digit (`\01`) is explicitly rejected. -/
theorem invalidText5NullDigit_rejected :
    let payload := Bytes.ofList [0x5c, 0x30, 0x31]
    decodeText5Units payload = .error (.invalidText5Escape payload) :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json5.invalidText5NullDigit_rejected

end Silmaril.Formats.Sqlite.Jsonb.Json5
