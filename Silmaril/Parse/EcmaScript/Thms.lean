module

public import Silmaril.Parse.EcmaScript.Defs

/-!
# Public facts about the ECMAScript slice parser

* `parser_ok_stop`: the byte parser is all-consuming; a successful run ends
  exactly at the end of its window. This is what a later integration into
  `Silmaril.Parse.ByteParse` grammars (`Sound`, `Complete`) relies on.
* `parse_eq`: running it on a whole byte array is UTF-8 decoding followed by
  `parseText` at offset `0`.
* Rejection of invalid UTF-8 before any tokenization.

Executable examples of accepted and rejected programs are in
`Silmaril.Parse.EcmaScript.Tests`.
-/

@[expose] public section

namespace Silmaril.Parse.EcmaScript

open Silmaril.Parse.ByteParse

theorem parser_ok_stop {goal : Goal} {input : ByteArray} {stop pos : Nat} {p : Program}
    {j : Nat} (h : parser goal input stop pos = .ok p j) : j = stop := by
  unfold parser at h
  split at h <;> (try split at h) <;> simp_all

theorem parse_eq (goal : Goal) (bytes : ByteArray) :
    parse goal bytes = match String.fromUTF8? bytes with
      | none => .error ⟨0, .utf8⟩
      | some text => parseText goal 0 text := by
  simp only [parse, runAll, parser, ByteArray.extract_zero_size]
  cases String.fromUTF8? bytes <;> simp only
  next text => cases parseText goal 0 text <;> simp

theorem parse?_rejects_invalid_utf8 (goal : Goal) : parse? goal [0xC0, 0x80] = none := by
  cases goal <;> decide

end Silmaril.Parse.EcmaScript
