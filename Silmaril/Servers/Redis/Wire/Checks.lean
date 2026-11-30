module

import Silmaril.Servers.Redis.Session.Defs
import Silmaril.Servers.Redis.Wire.Thms

namespace Silmaril.Servers.Redis.Wire

private def bytes (text : String) : Bytes := text.toUTF8.data.toList

/-! Quoted tails of bare words, tabs, and one CR removed before LF. -/

example : readFrame (bytes "  sEt\tpre'k\\'y'\tpre\"v v\"\r\n") =
    .ok ([bytes "sEt", bytes "prek'y", bytes "prev v"], []) := by cbv

example : readFrame (bytes "GET \"key\r\"\r\r\n") = .ok ([bytes "GET", bytes "key\r"], []) := by cbv

/-! Vertical tab and form feed are skipped between tokens and allowed after quotes.
They are literal within a bare token. -/

example : readFrame (bytes "GET \x0b\x0c'k'\x0b\x0c\n") = .ok ([bytes "GET", bytes "k"], []) := by cbv

example : readFrame (bytes "GET k\x0b\x0cy\n") =
    .ok ([bytes "GET", bytes "k\x0b\x0cy"], []) := by cbv

/-! Bare backslashes, single-quote escapes, double-quote byte escapes and fallback. -/

example : readFrame (bytes "DEL a\\b 'a\\nb\\\\c' 'a\\'b'\n") =
    .ok ([bytes "DEL", bytes "a\\b", bytes "a\\nb\\\\c", bytes "a'b"], []) := by cbv

example : readFrame (bytes "SET k \"\\x00\\xFf\\n\\r\\t\\b\\a\\q\\\\\\\"\\xZ1\\xA\"\r\n") =
    .ok ([bytes "SET", bytes "k", [0, 255, 10, 13, 9, 8, 7, 0x71, 0x5c, 0x22] ++ bytes "xZ1xA"],
      []) := by cbv

/-! No command, versus a command with an empty argument or an empty first argument. -/

example : readFrame (bytes "\r\n") = .ok ([], []) := by cbv
example : readFrame (bytes " \t\x0b\x0c\r\n") = .ok ([], []) := by cbv
example : readFrame (bytes "\"\"\n") = .ok ([[]], []) := by cbv
example : readFrame (bytes "GET ''\n") = .ok ([bytes "GET", []], []) := by cbv
example : (readFrame (bytes "GET ''\n")).map (fun (argv, _) => Syntax.parse argv) =
    .ok (.ok (.get [])) := by cbv
example : (readFrame (bytes "eChO \"\\x00\"\r\n")).map (fun (argv, _) => Session.parse argv) =
    .ok (.ok (.echo [0])) := by cbv

/-! The reader waits for LF even when a quote appears malformed. -/

example : readFrame [] = .error .incomplete := rfl
example : readFrame (bytes "GET \"key\r") = .error .incomplete := rfl
example : readFrame (bytes "GET \"key\r\n") = .error .invalid := by cbv
example : readFrame (bytes "GET \"key\"more") = .error .incomplete := rfl
example : readFrame (bytes "GET \"key\"more\n") = .error .invalid := by cbv
example : readFrame (bytes "GET 'key\\'\n") = .error .invalid := by cbv
example : readFrame (bytes "GET \"key\\\n") = .error .invalid := by cbv
example : readFrame (bytes "GET " ++ [0, 10]) = .error .invalid := rfl
example : readFrame (bytes "GET " ++ [128, 10]) = .error .invalid := rfl

/-! Both sides of the receive cap, without materializing a boundary-sized input in the proof. -/

private theorem rawSpace : Inline.Grammar.isLineByte 0x20 = true := rfl

private theorem readSpaces (n : Nat) : Inline.readFrame (List.replicate n 0x20) =
    if n > Inline.maxPrefixLength then .error .invalid else .error .incomplete := by
  unfold Inline.readFrame
  rw [List.takeWhile_replicate, List.dropWhile_replicate]
  simp [rawSpace]

example : Inline.readFrame (List.replicate 65536 0x20) = .error .incomplete :=
  (readSpaces 65536).trans rfl

example : Inline.readFrame (List.replicate 65537 0x20) = .error .invalid :=
  (readSpaces 65537).trans rfl

/-! Pipeline across both reader branches, then leave a truncated request untouched. -/

private def inlineGet : Bytes := bytes "GET ''\n"
private def bulkGet : Bytes := bytes "*2\r\n$3\r\nGET\r\n$1\r\nk\r\n"
private def truncated : Bytes := bytes "SET 'x"

example : readFrame (inlineGet ++ [0, 255]) = .ok ([bytes "GET", []], [0, 255]) := by cbv

example : (do
    let (first, suffix) ← readFrame (bytes "\n" ++ inlineGet ++ bulkGet ++ truncated)
    let (second, suffix) ← readFrame suffix
    let (third, rest) ← readFrame suffix
    pure (first, second, third, rest)) =
      .ok ([], [bytes "GET", []], [bytes "GET", bytes "k"], truncated) := by cbv

example : readFrame (bytes "'*'\n") = .ok ([bytes "*"], []) := by cbv
example : readFrame (bytes "*0\r\n") = .error .invalid := rfl

end Silmaril.Servers.Redis.Wire
