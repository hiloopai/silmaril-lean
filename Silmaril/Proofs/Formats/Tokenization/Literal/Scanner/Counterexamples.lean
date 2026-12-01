module

public import Silmaril.Formats.Tokenization.Literal.Scanner.Defs
import all Silmaril.Formats.Tokenization.Literal.Scanner.Defs
import Silmaril.Formats.Tokenization.Literal.Thms
import Silmaril.Proofs.Formats.Tokenization.Literal.Scanner.Views

public section

namespace Silmaril.Proofs.Formats.Tokenization.Literal.Scanner

open Silmaril.Formats.Tokenization.Literal
open Silmaril.Formats.Tokenization.Literal.Scanner

theorem greedy_extension_changes_scan :
    ∃ t u : CharTrie Nat, (SparseTrie.lookup t).Included (SparseTrie.lookup u) ∧
      scanString t ">=" = [⟨['>'], .matched 1⟩, ⟨['='], .matched 2⟩] ∧
      scanString u ">=" = [⟨['>', '='], .matched 3⟩] := by
  let t := CharTrie.ofEntries [(">", 1), ("=", 2)]
  refine ⟨t, t.insert ['>', '='] 3, ?_, ?_, ?_⟩
  · intro key value h
    rw [SparseTrie.lookup_insert]
    split
    · rename_i hk
      have he : key = ['>', '='] := (beq_iff_eq.mp hk).symm
      subst key
      change none = some value at h
      simp at h
    · exact h
  · decide +kernel
  · decide +kernel

theorem skip_loses_spacing :
    skipWhitespace (locate 0 (scanString (SparseTrie.empty : CharTrie Unit) "a b")) =
      skipWhitespace (locate 0 (scanString (SparseTrie.empty : CharTrie Unit) "a\tb")) ∧
    ("a b" : String) ≠ "a\tb" := by decide +kernel

theorem emission_loses_mapped_spelling :
    ∃ t : CharTrie (Option Nat),
      (scanString t "if").map Token.emit = (scanString t "else").map Token.emit ∧
      ("if" : String) ≠ "else" := by
  exact ⟨CharTrie.ofEntries [("if", some 1), ("else", some 1)], by decide +kernel⟩

-- The empty key, word prefixes and mixed-class keys cannot override lexical boundaries.
example :
    let t := CharTrie.ofEntries [("", 1), ("if", 2), ("if(", 3)]
    (scanString t "ifx if(" : List (Token Char Nat)) =
      [⟨"ifx".toList, .unknown⟩, ⟨[' '], .whitespace⟩,
       ⟨"if".toList, .matched 2⟩, ⟨['('], .unknown⟩] ∧ scanString t "" = [] := by decide +kernel

-- Presence survives the inner Option's none.
example :
    let t := CharTrie.ofEntries [("a", none), ("b", some 7), (" ", some 8)]
    (scanString t "a b c").map Token.emit =
      ([.literal ['a'], .whitespace [' '], .mapped 7, .whitespace [' '], .unknown ['c']] :
        List (Emission Char Nat)) := by decide +kernel

-- A punctuation miss probes the full remaining run before falling back to one character.
example :
    charQueries (CharTrie.ofEntries [("==", ())]) "a ==+-".toList =
      ["a".toList, "==+-".toList, "==+".toList, "==".toList, "+-".toList, ['+'], ['-']] := by
  decide +kernel

-- Spans over valid byte input count original bytes, including multibyte scalars.
example :
    let t := CharTrie.ofEntries [("é", none), (">=", some 9)]
    (scanBytes t.lower (utf8 "é>=")).map (locate 0) =
      (some [⟨0, 2, ⟨[0xc3, 0xa9], .matched none⟩⟩,
             ⟨2, 4, ⟨[0x3e, 0x3d], .matched (some 9)⟩⟩] :
        Option (List (Located UInt8 (Option Nat)))) := by
  dsimp only
  rw [scanBytes_lower]
  decide +kernel

-- An overlong sequence fails validation before scanning.
example : scanBytes (SparseTrie.empty : ByteTrie Unit) [0xc0, 0xaf] = none := by
  decide +kernel

end Silmaril.Proofs.Formats.Tokenization.Literal.Scanner
