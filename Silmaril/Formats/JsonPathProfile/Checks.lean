module

import Silmaril.Formats.JsonPathProfile.Thms
import Silmaril.Formats.JsonWire.Defs

/-! Kernel-checked profile examples on RFC 8259 input parsed by `JsonWire`. -/

namespace Silmaril.Formats.JsonPathProfile

attribute [local cbv_eval] RawSyn.toList_nil RawSyn.toList_cons
  RawSyn.toEntries_objNil RawSyn.toEntries_objCons

private def read (text : String) : Option (JsonWire.Ast) :=
  JsonWire.parse? ⟨text.toUTF8⟩

private def sample := read "{\"a.b\":[false,true,null],\"0\":\"zero\",\"\\uD83D\\uDE00\":true}"

private def rfcAt (root : Option JsonWire.Ast) (query : Rfc9535.Query) :
    Except Rfc9535.AdmissionError (Option (Lookup JsonWire.Decimal)) :=
  (Rfc9535.lower query).map fun path => root.map (resolve · path)

private def sqliteAt (root : Option JsonWire.Ast) (steps : SQLite.Path) :
    Except SQLite.AdmissionError (Option (Lookup JsonWire.Decimal)) :=
  (SQLite.lowerRead steps).map fun path => root.map (resolve · path)

private def rfcArrayIndex (i : Int) : Rfc9535.Query := [.child [.name "a.b"], .child [.index i]]

private def sqliteFromEnd (distance : Nat) : SQLite.Path :=
  [.quotedLabel "a.b", .fromEnd distance]

private def boolean (b : Bool) : JsonWire.Ast := .scalar (some (.bool b))

example : Rfc9535.lower (rfcArrayIndex (-2)) =
    .ok [.absolute (.key "a.b"), .fromEnd ⟨2, by decide⟩] := by cbv

example : SQLite.lowerRead (sqliteFromEnd 2) =
    .ok [.absolute (.key "a.b"), .fromEnd ⟨2, by decide⟩] := by cbv

example : rfcAt sample (rfcArrayIndex (-2)) = .ok (some (.ok (some (boolean true)))) :=
  by cbv

example : sqliteAt sample (sqliteFromEnd 2) = .ok (some (.ok (some (boolean true)))) :=
  by cbv

example : sqliteAt sample (sqliteFromEnd 3) = .ok (some (.ok (some (boolean false)))) :=
  by cbv

example : rfcAt sample (rfcArrayIndex (-1)) = .ok (some (.ok (some (.scalar none)))) := by cbv
example : sqliteAt sample (sqliteFromEnd 1) = .ok (some (.ok (some (.scalar none)))) := by cbv
example : rfcAt sample (rfcArrayIndex (-4)) = .ok (some (.ok none)) := by cbv
example : sqliteAt sample (sqliteFromEnd 4) = .ok (some (.ok none)) := by cbv
example : rfcAt (read "[]") [.child [.index (-1)]] = .ok (some (.ok none)) := by cbv
example : rfcAt sample [.child [.index (-1)]] = .ok (some (.ok none)) := by cbv

example : SQLite.lowerRead [.bareLabel "absent", .append] = .error .appendPosition := by cbv
example : SQLite.lowerRead [.fromEnd 0] = .error .zeroFromEnd := by cbv
example : SQLite.lowerRead [.bareLabel "a.b"] = .error (.invalidBareLabel "a.b") := by cbv
example : SQLite.lowerRead [.quotedLabel "\x00"] = .error (.nulInLabel "\x00") := by cbv

example : rfcAt sample [.child [.name "0"]] =
    .ok (some (.ok (some (.scalar (some (.string (JsonWire.stringUnits "zero"))))))) := by cbv
example : sqliteAt sample [.bareLabel "0"] =
    .ok (some (.ok (some (.scalar (some (.string (JsonWire.stringUnits "zero"))))))) := by cbv
example : sqliteAt sample [.index 0] = .ok (some (.ok none)) := by cbv
example : sqliteAt (read "[true]") [.index 0] =
    .ok (some (.ok (some (boolean true)))) := by cbv
example : sqliteAt (read "[true]") [.quotedLabel "0"] = .ok (some (.ok none)) := by cbv
example : sqliteAt (read "{\"q\\\"x\":true}") [.quotedLabel "q\"x"] =
    .ok (some (.ok (some (boolean true)))) := by cbv
example : rfcAt sample [.child [.name "😀"]] =
    .ok (some (.ok (some (boolean true)))) := by cbv

example : Rfc9535.lower [.child [.index 9007199254740991]] =
    .ok [.absolute (.index 9007199254740991)] := by cbv
example : Rfc9535.lower [.child [.index 9007199254740992]] =
    .error (.indexOutOfRange 9007199254740992) := by cbv
example : Rfc9535.lower [.child [.index (-9007199254740992)]] =
    .error (.indexOutOfRange (-9007199254740992)) := by cbv

example : Rfc9535.lower [.child [.wildcard]] = .error (.nonSingular (.child [.wildcard])) := by cbv
example : Rfc9535.lower [.child [.index 0, .index 1]] =
    .error (.nonSingular (.child [.index 0, .index 1])) := by cbv
example : Rfc9535.lower [.descendant [.name "0"]] =
    .error (.nonSingular (.descendant [.name "0"])) := by cbv
example : Rfc9535.lower [.child [.slice]] = .error (.nonSingular (.child [.slice])) := by cbv
example : Rfc9535.lower [.child [.filter]] = .error (.nonSingular (.child [.filter])) := by cbv
example : Rfc9535.lower [.child []] = .error .emptyChild := by cbv

private def fallback := boolean false

example : sample.map (resolveD · [.absolute (.key "a.b"), .fromEnd ⟨1, by decide⟩] fallback) =
    some (.ok (.scalar none)) := by cbv
example : sample.map (resolveD · [.absolute (.key "a.b"), .fromEnd ⟨4, by decide⟩] fallback) =
    some (.ok fallback) := by cbv
example : (read "{\"k\":null,\"\\u006b\":true}").map (resolveD · [.absolute (.key "k")] fallback) =
    some (.error (.duplicateKey "k")) := by cbv

example : SQLite.project (N := JsonWire.Decimal) none = .ok .null := rfl
example : SQLite.project (N := JsonWire.Decimal) (some (.scalar none)) = .ok .null := rfl
example : SQLite.project (N := JsonWire.Decimal) (some (.scalar (some (.bool true)))) =
    .ok (.integer 1) := rfl
example : (read "\"a\\u0000b\"").map (SQLite.project ∘ some) =
    some (.ok (.text (Silmaril.SQLite.Relational.Text.utf8 "a\x00b"))) := by cbv
example : (read "\"\\uD800\"").map (SQLite.project ∘ some) =
    some (.error .nonScalarUnicode) := by cbv
example : read "1" = read "1e0" := by cbv
example : (read "1e0").map (SQLite.project ∘ some) = some (.error .number) := by cbv
example : (read "[]").map (SQLite.project ∘ some) = some (.error .container) := by cbv

end Silmaril.Formats.JsonPathProfile
