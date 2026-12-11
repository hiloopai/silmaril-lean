module

public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Lexicon.Defs
public import Silmaril.Logic.Lem.Surface.Lexer.Priority.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Lexicon

/-! # Agreement of lexical priority with the numbered grammar's terminals -/

public section
namespace Silmaril.Logic.Lem.Surface.Parser.Certificate

open Lexer

/-- Exact matches precede the eight overlapping operator families.
The suffix of the run has arbitrary length. -/
theorem Lexicon.operator_tag {c xs} (ho : opChar c) (hn : punctuation c = false) (ha : xs.all opChar) :
    ∃ t, Lexicon.operator? c xs = some t ∧ tag (symbolicKind c xs) = some t :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.operator_tag ho hn ha

theorem form_tag {xs k} (h : TokenForm xs k) : (tag k).isSome :=
  Proofs.Logic.Lem.Surface.Parser.Certificate.tag_total h

/-- No successful tokenization contains an unclassified token, even on
inputs that fail to parse. -/
theorem tokenize_tag {filename source ts t} (h : tokenize filename source = .ok ts)
    (ht : t ∈ ts.toList) : (tag t.kind).isSome := by
  by_cases he : t.kind = .eof
  · rw [he]; rfl
  obtain ⟨_, _, _, _, _, _, _, hf, _⟩ := (tokenize_ok_iff.mp h).lexeme ht he
  exact form_tag hf

end Silmaril.Logic.Lem.Surface.Parser.Certificate
