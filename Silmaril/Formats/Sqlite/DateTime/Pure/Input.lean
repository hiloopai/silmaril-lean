module

public import Silmaril.Formats.Sqlite.DateTime.Pure.Number

/-! SQL argument materialization and initial datetime parsing. -/

public section

namespace Silmaril.Formats.Sqlite.DateTime.Pure

open Silmaril.SQLite.Relational (SqlValue Text TextEncoding)

inductive StageError where
  | null
  | unsupported (reason : Unsupported)
  deriving DecidableEq, Repr

/-- A failed date stage either produces ordinary SQL NULL or reaches an
operation outside the modeled profile. -/
abbrev Stage := Except StageError

inductive CurrentTime where
  | omitted
  | now
  | subsec
  deriving DecidableEq, Repr

inductive Initial where
  | state (value : DateState)
  | current (request : CurrentTime)
  deriving DecidableEq

private def utf8Bytes (c : Nat) : List UInt8 :=
  let tail := fun (n : Nat) => (128 + n % 64).toUInt8
  if c < 128 then [c.toUInt8]
  else if c < 2048 then [(192 + c / 64).toUInt8, tail c]
  else if c < 65536 then [(224 + c / 4096).toUInt8, tail (c / 64), tail c]
  else [(240 + c / 262144).toUInt8, tail (c / 4096), tail (c / 64), tail c]

private def utf16Units (little : Bool) : List UInt8 → List Nat
  | a :: b :: rest =>
    (if little then a.toNat + 256 * b.toNat else 256 * a.toNat + b.toNat) ::
      utf16Units little rest
  | _ => []

-- The pinned build has SQLITE_REPLACE_INVALID_UTF disabled. Any surrogate
-- consumes a following unit if present, and a trailing surrogate is copied.
private def transcodeUtf16 : List Nat → List UInt8
  | [] => []
  | c :: rest =>
    if 0xd800 ≤ c && c < 0xe000 then
      match rest with
      | [] => utf8Bytes c
      | c2 :: tail => utf8Bytes (0x10000 + (c % 1024) * 1024 + c2 % 1024) ++ transcodeUtf16 tail
    else utf8Bytes c ++ transcodeUtf16 rest

private def textBytes (text : Text) : ByteArray :=
  match text.encoding with
  | .utf8 => text.bytes
  | enc =>
    ⟨(transcodeUtf16 (utf16Units (enc == .utf16le) text.bytes.data.toList)).toArray⟩

/-- The UTF-8 bytes observed by SQLite's text reader, before C-string
termination. BLOB and UTF-8 inputs preserve bytes, including invalid UTF-8. -/
def materializeText : SqlValue → Option ByteArray
  | .null => none
  | .blob bytes => some bytes
  | .text text => some (textBytes text)
  | .integer n => some (toString n.toInt).toUTF8
  | .real r => some (Number.general (Float.Model.ofBits r.bits) true).toUTF8

/-- Read an initial argument with the fixed core's civil parser. Omission or
a clock token requests the statement iJD from the caller. -/
def parseInitial (arg : Option SqlValue) : Stage Initial := do
  let some arg := arg | return .current .omitted
  match arg with
  | .integer n => return .state (setRawDateNumber (Float.Model.ofInt64 n))
  | .real r => return .state (setRawDateNumber (Float.Model.ofBits r.bits))
  | _ =>
    let some bytes := materializeText arg | throw .null
    let input := Internal.cString bytes
    if let some state := Internal.parseFixed input then
      if state.error == some .nonfiniteSeconds || state.hms.any (fun h => !h.seconds.isFinite) then
        throw (.unsupported .nonfiniteFraction)
      return .state state
    let name := String.ofList (input.map Char.toLower)
    if name == "now" then return .current .now
    if let some r := Number.parseDecimal input then return .state (setRawDateNumber r)
    if name == "subsec" || name == "subsecond" then return .current .subsec
    throw .null

/-- Resume `setDateTimeToCurrent`. A reply of zero, a negative reply, or a
failed read yields NULL. The omitted-argument path skips `finish` in SQLite. -/
@[expose] def supplyCurrent (request : CurrentTime) (reply : Option IJD) : Stage DateState := do
  let some jd := reply | throw .null
  if jd ≤ 0 then throw .null
  return { iJD := some jd, isUtc := true, useSubsec := request == .subsec }

/-- Compute and validate the final iJD. The argument count includes the
explicit time-value and its modifiers, excluding a strftime format. -/
@[expose] def finish (argc : Nat) (state : DateState) : Stage DateState :=
  match state.finish argc with
  | .ok state => .ok state
  | .error .invalidDate => .error .null
  | .error .nonfiniteSeconds => .error (.unsupported .nonfiniteFraction)

end Silmaril.Formats.Sqlite.DateTime.Pure
