module

public import Silmaril.Logic.Lem.Surface.Lexer.Source.Defs
import Silmaril.Proofs.Logic.Lem.Surface.Lexer
import Silmaril.Proofs.Logic.Lem.Surface.Lexer.Literals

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

/-- Character tokens retain both the spelling and the numeric value. -/
theorem Stream.char_code {source : String} {ts t raw code} (h : Stream 0 source.toList ts)
    (ht : t ∈ ts) (hk : t.kind = .literal (.char raw code)) :
    Slice source t.span ('#' :: '\'' :: raw.toList ++ ['\'']) ∧ CharCode raw.toList code := by
  obtain ⟨xs, hx, _, hs⟩ := h.slice ht (by simp [hk])
  rw [hk] at hs
  cases hs with | char hc => simpa using And.intro hx hc

/-- Exact grammar for the unquoted body, before UTF-8 validation. -/
theorem readStringBytes?_iff {body bytes} :
    readStringBytes? body = some bytes ↔ ∃ raw, StringBody body.toList raw bytes.data.toList :=
  Proofs.Logic.Lem.Surface.Lexer.readStringBytes?_iff

/-- Removing line splices preserves the bytes. -/
theorem StringBody.spliced {xs raw bs} (h : StringBody xs raw bs) : StringBody raw raw bs :=
  Proofs.Logic.Lem.Surface.Lexer.spliced h

/-- Every list of bytes has a canonical spelling with no line splices. -/
theorem escapeStringBytes_spec (bs : List UInt8) :
    StringBody (escapeStringBytes bs).toList (escapeStringBytes bs).toList bs :=
  Proofs.Logic.Lem.Surface.Lexer.escapeStringBytes_spec bs

@[simp] theorem readStringBytes?_escape (bs : List UInt8) :
    readStringBytes? (escapeStringBytes bs) = some bs.toByteArray :=
  readStringBytes?_iff.mpr ⟨_, by simpa using escapeStringBytes_spec bs⟩

/-- A body satisfying the grammar, enclosed in quotes, lexes to the given
string and EOF exactly when the complete payload is valid UTF-8. -/
theorem StringBody.tokenize {xs raw bs} (hd : StringBody xs raw bs) (filename : String) :
    let source := String.ofList ('"' :: xs ++ ['"'])
    ∃ q : Position, q.offset = source.utf8ByteSize ∧
      (tokenize filename source).toOption = (String.fromUTF8? bs.toByteArray).map (fun s =>
        #[⟨.literal (.str (String.ofList raw) s), ⟨{file := filename}, q⟩, .adjacent⟩,
          ⟨.eof, ⟨q,q⟩, .adjacent⟩]) :=
  Proofs.Logic.Lem.Surface.Lexer.string_source hd filename

/-- For any string token in a file, rereading its physical body or its
spliced spelling yields exactly the bytes of the decoded field. -/
theorem Stream.string_bytes {source : String} {ts t raw decoded} (h : Stream 0 source.toList ts)
    (ht : t ∈ ts) (hk : t.kind = .literal (.str raw decoded)) :
    ∃ xs, Slice source t.span ('"' :: xs ++ ['"']) ∧
      StringBody xs raw.toList (Literal.stringBytes decoded) ∧
      readStringBytes? (String.ofList xs) = some decoded.toUTF8 ∧
      readStringBytes? raw = some decoded.toUTF8 :=
  Proofs.Logic.Lem.Surface.Lexer.string_bytes h ht hk

end Silmaril.Logic.Lem.Surface.Lexer
