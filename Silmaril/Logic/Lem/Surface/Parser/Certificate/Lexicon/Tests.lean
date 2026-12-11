module

import Silmaril.Logic.Lem.Surface.Parser.Certificate.Lexicon.Thms
import Silmaril.Logic.Lem.Surface.Parser.Certificate.Mly.Thms

/-! # Lexical selection on the physical input -/

open Silmaril.Logic.Lem.Surface Lexer Parser.Certificate

-- The original inputs to the numbered derivation have maximal lexemes.
example {d text fn src f} (hd : Mly.Records d text) (hf : parseFileNamed fn src = .ok f) :
    ∃ ts : Array Token, Partition {file := f.filename} .adjacent f.source.toList ts.toList ∧
      Builds (d.rows.map Prod.fst).toArray ts ["file"] 0 [.decls f.decls] ts.size := by
  obtain ⟨_, _, ts, hl, hb, _⟩ := hd.parsed hf
  exact ⟨ts, partition_iff.mpr hl, hb⟩

-- A shorter keyword and a falsely claimed name at the exact keyword are both excluded.
example {p rest k} : ¬ Lexical p ['l','e','t'] ('x' :: rest) k := by
  intro h
  have hf := TokenForm.ident (xs := ['l','e','t','x']) ⟨_, _, rfl, rfl, rfl⟩
  have := ((lexical_iff_longest.mp h).2 _ ⟨rest, rfl⟩ (.inl ⟨_, hf⟩)).length_le
  contradiction

example : ¬ TokenForm "let".toList (.name "let") := by
  intro h
  have eq := h.unique (.ident ⟨'l', ['e','t'], rfl, rfl, rfl⟩)
  contradiction

example (p : Position) : Lexical p ['#','1'] [] (.literal (.bit true)) :=
  (TokenForm.bit (b := true)).alone p

-- A directive wins anywhere on the physical line even if the number overflows.
example {p notes rest k} (h : notes.all lineChar) : ¬ Lexical p ['#','1'] (notes ++ '\n' :: rest) k := by
  intro hl
  have hs := SkipStart.line (spaces := []) (c := '1') rfl rfl h
  have := ((lexical_iff_longest.mp hl).2 _ ⟨rest, by simp⟩ (.inr hs)).length_le
  simp at this

-- An unclosed comment is an error. It cannot be reinterpreted as two tokens.
example {p rest k} : ¬ Lexical p ['('] ('*' :: rest) k := by
  intro h
  have := ((lexical_iff_longest.mp h).2 _ ⟨rest, rfl⟩ (.inr .comment)).length_le
  contradiction

-- UTF-8 bytes of the escaped name are read back as Latin-1.
example : TokenForm ['\\','\\','λ'] (.name "Î»") :=
  TokenForm.escaped (xs := ['λ']) (by decide) rfl

example : Lexicon.operator? '*' ['*','+'] = some "StarstarX" ∧
    Lexicon.operator? '*' ['+'] = some "StarX" := by
  simp [Lexicon.operator?, Lexicon.fixed, Lexicon.families, Lexicon.Family.accepts]
  decide +kernel

example : Lexicon.operator? '>' ['='] = some "GtEq" ∧
    Lexicon.operator? '>' ['=','+'] = some "GtEqX" := by
  simp [Lexicon.operator?, Lexicon.fixed, Lexicon.families, Lexicon.Family.accepts]
  decide +kernel
