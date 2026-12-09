module

public import Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseProfile

/-! # The legacy-parser law on the canonical token profile

For every token list `ts` in the profile (`InProfile`: fixed spellings and ASCII
identifiers, canonically spaced, no two consecutive quotes):

* **Lexing, proved for both lexers.** The legacy fragment lexer `Wax.lex` produces
  `ts.map PTok.frag` and then `eof` (`frag_lex`). The full lexer `Full.lexString`, which
  includes its own strict UTF-8 decoder, produces `ts.map PTok.full` and then `eof`
  (`full_lex`). The full token stream is the fragment stream under `translate`
  (`lex_translate`).

  The full-side proof analyses the full lexer's longest-match automaton (`Lex.best` over all
  of `lexer.ml`'s rules). The fragment-side proof analyses its own longest-match scanner.
  The facts about the 113 shared spellings are kernel-checked by `decide`.
* **Reduction, proved.** `ParserAgreesOn (spell ts)` holds exactly when the grammar
  obligation `TokenGrammarAgrees` holds on the two lexers' outputs (`parserAgreesOn_iff`).
  So on this profile, the legacy-parser law is a statement about the two parsers on token
  streams of known kinds, and nothing more.
* **Not proved here: the grammar obligation.** `parserAgreesOn_of_grammar` gives
  `ParserAgreesOn (spell ts)` from it.

**Exclusions** (outside the profile, so not covered):
* numeric, character and string literals;
* comments, and whitespace other than single spaces;
* non-ASCII text (the fragment lexer rejects non-ASCII identifiers, a documented
  divergence).

**Mismatches:** none found between the two lexers on the profile.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Fragment.ParseProfile

open Silmaril.Wasm.Wax.Full

/-- The legacy fragment lexer on a canonical spelling. -/
theorem frag_lex {ts : List PTok} (hp : InProfile ts = true) :
    ∃ fts, Silmaril.Wasm.Wax.lex (spell ts) = .ok fts ∧
      fts.toList.map (·.tok) = ts.map PTok.frag ++ [.eof] :=
  Proofs.TOP.frag_lex hp

/-- The full lexer (strict UTF-8 decoding included) on a canonical spelling. -/
theorem full_lex {ts : List PTok} (hp : InProfile ts = true) :
    ∃ lts, lexString (spell ts) = .ok lts ∧ lts.toList.map (·.tok) = ts.map PTok.full ++ [.eof] :=
  Proofs.TOP.full_lex hp

/-- The token translation relates the two lexers' kinds. -/
theorem translate_frag (t : PTok) : translate t.frag = t.full :=
  Proofs.RED.translate_frag t

/-- **Lexing correspondence:** the full token stream is the translated fragment stream. -/
theorem lex_translate {ts : List PTok} (hp : InProfile ts = true) :
    ∃ fts lts, Silmaril.Wasm.Wax.lex (spell ts) = .ok fts ∧ lexString (spell ts) = .ok lts ∧
      lts.toList.map (·.tok) = (fts.toList.map (·.tok)).map translate :=
  Proofs.RED.lex_translate hp

/-- **Reduction:** on the profile, the legacy-parser law is exactly the grammar obligation on
the two lexers' outputs. -/
theorem parserAgreesOn_iff {ts : List PTok} (hp : InProfile ts = true) :
    ∃ fts lts, Silmaril.Wasm.Wax.lex (spell ts) = .ok fts ∧ lexString (spell ts) = .ok lts ∧
      (ParserAgreesOn (spell ts) ↔ TokenGrammarAgrees fts lts) :=
  Proofs.RED.agrees_iff hp

/-- The legacy-parser law on a profile source, from the grammar obligation. -/
theorem parserAgreesOn_of_grammar {ts : List PTok} (hp : InProfile ts = true)
    (hg : ∀ fts lts, Silmaril.Wasm.Wax.lex (spell ts) = .ok fts → lexString (spell ts) = .ok lts →
      TokenGrammarAgrees fts lts) :
    ParserAgreesOn (spell ts) := by
  obtain ⟨fts, lts, hf, hl, hiff⟩ := parserAgreesOn_iff hp
  exact hiff.mpr (hg fts lts hf hl)

end Silmaril.Wasm.Wax.Full.Fragment.ParseProfile
