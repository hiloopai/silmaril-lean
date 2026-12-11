module

public import Silmaril.Logic.Lem.Surface.Lexer.Grammar.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Program.Thms
import all Silmaril.Logic.Lem.Surface.Defs

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Lexer

theorem parseFileNamed_source_iff {filename source f} :
    parseFileNamed filename source = .ok f ↔ f.filename = filename ∧ f.source = source ∧ f.decls ≠ [] ∧
      ∃ ts : Array Token, ScanSyntax {file := filename} .adjacent source.toList (.ok ts.toList) ∧
        Parser.Series Eq (Parser.ProgramItem ts) 0 f.decls (ts.size - 1) := by
  simp only [Silmaril.Logic.Lem.Surface.parseFileNamed_grammar, tokenize_iff, Except.map]

theorem parseFileNamed_lex_error {filename} {source : String} {d}
    (hd : ScanSyntax {file := filename} .adjacent source.toList (.error d)) :
    parseFileNamed filename source = .error d := by
  rw [parseFileNamed, (tokenize_iff (r := .error d)).mpr hd]; rfl

theorem parseFileNamed_rejected_iff {filename source} :
    (∃ d, parseFileNamed filename source = .error d) ↔
      (∃ d, ScanSyntax {file := filename} .adjacent source.toList (.error d)) ∨
      (∃ ts : Array Token, ScanSyntax {file := filename} .adjacent source.toList (.ok ts.toList) ∧
        ¬ ∃ ds, ds ≠ [] ∧ Parser.Series Eq (Parser.ProgramItem ts) 0 ds (ts.size - 1)) := by
  constructor
  · intro h
    cases hl : tokenize filename source with
    | error d => exact .inl ⟨d, tokenize_iff.mp hl⟩
    | ok ts => exact .inr ⟨ts, tokenize_iff.mp hl, (parseFileNamed_error_iff hl).mp h⟩
  · rintro (⟨d, hd⟩ | ⟨ts, ht, hn⟩)
    · exact ⟨d, parseFileNamed_lex_error hd⟩
    · exact (parseFileNamed_error_iff ((tokenize_iff (r := .ok ts)).mpr ht)).mpr hn

theorem covers_slice {ts i j s} {source : String} (hc : Parser.Covers ts i j s)
    (hs : Lexer.Stream 0 source.toList ts.toList) : ∃ xs, Slice source s xs ∧ xs ≠ [] := by
  have hl := (hc.bounds hs).2.1
  obtain ⟨_, k, l, a, b, ha, hb, hk, hm, rfl⟩ := hc
  obtain ⟨_, hx, _⟩ := (ha.source hk hs).2
  obtain ⟨_, hy, _⟩ := (hb.source hm hs).2
  exact hx.between hy hl

theorem parseFileNamed_decl_slice {filename source f d} (h : parseFileNamed filename source = .ok f)
    (hd : d ∈ f.decls) : ∃ xs, Slice source d.span xs ∧ xs ≠ [] := by
  obtain ⟨_, _, _, ts, ht, hp⟩ := parseFileNamed_source_iff.mp h
  obtain ⟨_, _, _, _, item⟩ := hp.program_member hd
  obtain ⟨_, hr⟩ := item.range
  exact covers_slice hr.1 ht.stream

end Silmaril.Proofs.Logic.Lem.Surface.Parser
