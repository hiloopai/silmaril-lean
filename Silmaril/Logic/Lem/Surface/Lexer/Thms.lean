module

public import Silmaril.Logic.Lem.Surface.Lexer.Source.Defs
import Silmaril.Proofs.Logic.Lem.Surface.Lexer

/-! # Source guarantees of the public Lem lexer -/

public section
namespace Silmaril.Logic.Lem.Surface.Lexer

/-- Every successful run partitions the entire input at character boundaries. -/
theorem tokenize_stream {filename source ts} (h : tokenize filename source = .ok ts) :
    Stream 0 source.toList ts.toList :=
  Proofs.Logic.Lem.Surface.Lexer.tokenize_stream h

/-- Even on malformed input, the diagnostic covers a nonempty range within
the physical file. This excludes the scanner's zero-width budget failure. -/
theorem tokenize_error {filename source d} (h : tokenize filename source = .error d) :
    d.span.start.offset < d.span.stop.offset ∧ d.span.stop.offset ≤ source.utf8ByteSize :=
  Proofs.Logic.Lem.Surface.Lexer.tokenize_error h

theorem Stream.ends {i cs ts} (h : Stream i cs ts) :
    ∃ pre p g, ts = pre ++ [⟨.eof, ⟨p,p⟩, g⟩] ∧ p.offset = i + byteSize cs ∧
      ∀ t ∈ pre, t.kind ≠ .eof :=
  Proofs.Logic.Lem.Surface.Lexer.ends h

theorem Stream.length_le {i cs ts} (h : Stream i cs ts) : ts.length ≤ cs.length + 1 :=
  Proofs.Logic.Lem.Surface.Lexer.length_le h

theorem Stream.ordered {i cs ts} (h : Stream i cs ts) :
    ts.Pairwise (fun t u => t.span.stop.offset ≤ u.span.start.offset) :=
  Proofs.Logic.Lem.Surface.Lexer.ordered h

theorem Stream.slice {source : String} {ts t} (h : Stream 0 source.toList ts) (ht : t ∈ ts)
    (hne : t.kind ≠ .eof) : ∃ xs, Slice source t.span xs ∧ xs ≠ [] ∧ Spelling t.kind xs :=
  Proofs.Logic.Lem.Surface.Lexer.slice h ht hne

theorem Slice.bounds {source s xs} (h : Slice source s xs) (hn : xs ≠ []) :
    s.start.offset < s.stop.offset ∧ s.stop.offset ≤ source.utf8ByteSize :=
  Proofs.Logic.Lem.Surface.Lexer.bounds h hn

/-- The interval can be used directly with the byte array API. -/
theorem Slice.extract {source s xs} (h : Slice source s xs) :
    source.toByteArray.extract s.start.offset s.stop.offset = (String.ofList xs).toByteArray :=
  Proofs.Logic.Lem.Surface.Lexer.extract h

end Silmaril.Logic.Lem.Surface.Lexer
