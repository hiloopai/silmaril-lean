module

public import Silmaril.Logic.Lem.Surface.Lexer.Grammar.Defs
public import Silmaril.Logic.Lem.Surface.Lexer.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Lexer
import Silmaril.Proofs.Logic.Lem.Surface.Lexer.Atoms
import Silmaril.Proofs.Logic.Lem.Surface.Lexer.Runs
import Silmaril.Proofs.Logic.Lem.Surface.Lexer.Scan

/-! # Lem character grammar and exact scanner results -/

public section
namespace Silmaril.Logic.Lem.Surface.Lexer

theorem byteSize_bounds (xs : List Char) : xs.length ≤ byteSize xs ∧ byteSize xs ≤ 4 * xs.length :=
  Proofs.Logic.Lem.Surface.Lexer.byteSize_bounds xs

theorem after_append (p : Position) (xs ys : List Char) : after p (xs ++ ys) = after (after p xs) ys :=
  Proofs.Logic.Lem.Surface.Lexer.after_append p xs ys

theorem Run.longest {ok xs rest ys} (h : Run ok xs rest) (hp : ys <+: xs ++ rest) (ha : ys.all ok = true) :
    ys <+: xs :=
  Proofs.Logic.Lem.Surface.Lexer.run_longest h hp ha

/-- Alphabetic words and numerals cannot be displaced by trivia or quoted forms. -/
theorem Lexical.ident (p : Position) {xs rest} (h : VariableText xs) (he : rest.head?.any identChar = false) :
    Lexical p xs rest (word (String.ofList xs)) :=
  Proofs.Logic.Lem.Surface.Lexer.ident p h he

theorem Lexical.numeric (p : Position) {xs rest n} (h : NumberSyntax xs rest n) :
    Lexical p xs rest (.literal (.num (String.ofList xs) n)) :=
  Proofs.Logic.Lem.Surface.Lexer.numeric p h

/-- For arbitrary input, even at intermediate logical locations. -/
theorem ScanSyntax.total (p : Position) (g : Gap) (cs : List Char) : ∃ r, ScanSyntax p g cs r :=
  Proofs.Logic.Lem.Surface.Lexer.grammar_total p g cs

theorem ScanSyntax.unique {p g cs r s} (h : ScanSyntax p g cs r) (hs : ScanSyntax p g cs s) : r = s :=
  Proofs.Logic.Lem.Surface.Lexer.unique h hs

/-- Both success and failure, with every payload, gap, position and diagnostic field. -/
theorem tokenize_iff {filename source r} :
    tokenize filename source = r ↔ ScanSyntax {file := filename} .adjacent source.toList (r.map Array.toList) :=
  Proofs.Logic.Lem.Surface.Lexer.tokenize_iff

theorem ScanSyntax.stream {p g cs ts} (h : ScanSyntax p g cs (.ok ts)) : Stream p.offset cs ts :=
  Proofs.Logic.Lem.Surface.Lexer.stream h

/-- The actual suffix is available for checking longest match and overlapping forms. -/
theorem ScanSyntax.lexeme {filename} {source : String} {ts t}
    (h : ScanSyntax {file := filename} .adjacent source.toList (.ok ts)) (ht : t ∈ ts) (hk : t.kind ≠ .eof) :
    ∃ pre xs rest, source.toList = pre ++ xs ++ rest ∧ t.span.start.offset = byteSize pre ∧
      t.span.stop = after t.span.start xs ∧ Slice source t.span xs ∧ Lexical t.span.start xs rest t.kind :=
  Proofs.Logic.Lem.Surface.Lexer.lexeme h ht hk

theorem ScanSyntax.error_slice {filename} {source : String} {d}
    (h : ScanSyntax {file := filename} .adjacent source.toList (.error d)) :
    ∃ xs, Slice source d.span xs ∧ xs ≠ [] ∧ d.span.stop = after d.span.start xs :=
  Proofs.Logic.Lem.Surface.Lexer.error_slice h

/-- Convert byte endpoints to scalar boundaries before indexing the list of characters. -/
theorem Slice.scalars {source s xs} (h : Slice source s xs) :
    ∃ i j, i ≤ j ∧ j ≤ source.toList.length ∧ xs = (source.toList.take j).drop i ∧
      s.start.offset = byteSize (source.toList.take i) ∧ s.stop.offset = byteSize (source.toList.take j) :=
  Proofs.Logic.Lem.Surface.Lexer.scalars h

theorem Slice.unique {source s xs ys} (h : Slice source s xs) (hs : Slice source s ys) : xs = ys :=
  String.ofList_inj.mp (String.toByteArray_inj.mp (h.extract.symm.trans hs.extract))

theorem Slice.between {source a b xs ys} (ha : Slice source a xs) (hb : Slice source b ys)
    (hlt : a.start.offset < b.stop.offset) : ∃ zs, Slice source ⟨a.start, b.stop⟩ zs ∧ zs ≠ [] :=
  Proofs.Logic.Lem.Surface.Lexer.between ha hb hlt

end Silmaril.Logic.Lem.Surface.Lexer
