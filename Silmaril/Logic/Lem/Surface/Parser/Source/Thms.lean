module

public import Silmaril.Logic.Lem.Surface.Lexer.Grammar.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Program.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Source

/-! # Lem file parsing from the character grammar -/

public section
namespace Silmaril.Logic.Lem.Surface

open Lexer

/-- Exact file and located tree equivalence over a grammatical character partition. -/
theorem parseFileNamed_source_iff {filename source f} :
    parseFileNamed filename source = .ok f ↔ f.filename = filename ∧ f.source = source ∧ f.decls ≠ [] ∧
      ∃ ts : Array Token, ScanSyntax {file := filename} .adjacent source.toList (.ok ts.toList) ∧
        Parser.Series Eq (Parser.ProgramItem ts) 0 f.decls (ts.size - 1) :=
  Proofs.Logic.Lem.Surface.Parser.parseFileNamed_source_iff

/-- Lexical diagnostics propagate unchanged, even after a syntactically invalid prefix. -/
theorem parseFileNamed_lex_error {filename} {source : String} {d}
    (hd : ScanSyntax {file := filename} .adjacent source.toList (.error d)) :
    parseFileNamed filename source = .error d :=
  Proofs.Logic.Lem.Surface.Parser.parseFileNamed_lex_error hd

/-- A file fails lexically or has no nonempty, complete declaration derivation.
The grammatical alternatives are disjoint by `ScanSyntax.unique`. -/
theorem parseFileNamed_rejected_iff {filename source} :
    (∃ d, parseFileNamed filename source = .error d) ↔
      (∃ d, ScanSyntax {file := filename} .adjacent source.toList (.error d)) ∨
      (∃ ts : Array Token, ScanSyntax {file := filename} .adjacent source.toList (.ok ts.toList) ∧
        ¬ ∃ ds, ds ≠ [] ∧ Parser.Series Eq (Parser.ProgramItem ts) 0 ds (ts.size - 1)) :=
  Proofs.Logic.Lem.Surface.Parser.parseFileNamed_rejected_iff

/-- Any covered non-EOF interval selects whole scalars, including intervening trivia. -/
theorem Parser.Covers.slice {ts i j s} {source : String} (hc : Parser.Covers ts i j s)
    (hs : Lexer.Stream 0 source.toList ts.toList) : ∃ xs, Slice source s xs ∧ xs ≠ [] :=
  Proofs.Logic.Lem.Surface.Parser.covers_slice hc hs

/-- Top-level declaration ranges exclude an optional following separator. -/
theorem parseFileNamed_decl_slice {filename source f d} (h : parseFileNamed filename source = .ok f)
    (hd : d ∈ f.decls) : ∃ xs, Slice source d.span xs ∧ xs ≠ [] :=
  Proofs.Logic.Lem.Surface.Parser.parseFileNamed_decl_slice h hd

end Silmaril.Logic.Lem.Surface
