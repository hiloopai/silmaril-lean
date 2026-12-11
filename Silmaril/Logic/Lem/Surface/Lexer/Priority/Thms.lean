module

public import Silmaril.Logic.Lem.Surface.Lexer.Priority.Defs
public import Silmaril.Logic.Lem.Surface.Lexer.Grammar.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Lexer.Priority

/-! # Lem lexer correctness for longest matching token forms -/

public section
namespace Silmaril.Logic.Lem.Surface.Lexer

theorem word_eq_identifierKind {s : String} (h : VariableText s.toList) : word s = identifierKind s :=
  Proofs.Logic.Lem.Surface.Lexer.word_eq h

/-- Only these six markers can precede nonempty radix digits. -/
theorem radix_exact (c : Char) :
    radix c = if c = 'x' ∨ c = 'X' then 16 else if c = 'o' ∨ c = 'O' then 8
      else if c = 'b' ∨ c = 'B' then 2 else 0 :=
  Proofs.Logic.Lem.Surface.Lexer.radix_exact c

/-- A line starting at any hash with the indicated spelling is a directive.
The bound on its line number is checked after lexical selection. -/
theorem directive_iff_start {p cs rest} :
    (∃ q, Directive p cs q rest) ↔ ∃ xs, SkipStart xs ∧ '#' :: cs = xs ++ rest := by
  constructor
  · rintro ⟨_, h⟩; obtain ⟨xs, hs, he, _⟩ := Proofs.Logic.Lem.Surface.Lexer.directive_start h; exact ⟨xs, hs, he⟩
  · rintro ⟨_, h, he⟩; exact Proofs.Logic.Lem.Surface.Lexer.directive_of_start p h he

/-- Equivalence for an arbitrary suffix, even when scanning that suffix fails. -/
theorem lexical_iff_longest {p xs rest k} : Lexical p xs rest k ↔ TokenForm xs k ∧ Longest xs rest :=
  Proofs.Logic.Lem.Surface.Lexer.lexical_iff

/-- On prefixes of the same UTF-8 input, comparing byte widths gives the same winner. -/
theorem longest_iff_bytes {xs rest} : Longest xs rest ↔
    ∀ ys, ys <+: xs ++ rest → ((∃ k, TokenForm ys k) ∨ SkipStart ys) → byteSize ys ≤ byteSize xs :=
  Proofs.Logic.Lem.Surface.Lexer.longest_bytes

theorem Lexical.unique {p xs rs k ys ts l} (h : Lexical p xs rs k) (g : Lexical p ys ts l)
    (he : xs ++ rs = ys ++ ts) : xs = ys ∧ rs = ts ∧ k = l :=
  Proofs.Logic.Lem.Surface.Lexer.lexical_unique h g he

theorem TokenForm.alone {xs k} (h : TokenForm xs k) (p : Position) : Lexical p xs [] k :=
  lexical_iff_longest.mpr ⟨h, fun _ hp _ => by simpa using hp⟩

/-- Equal spellings have identical payloads, including the reserved-word choice. -/
theorem TokenForm.unique {xs k l} (h : TokenForm xs k) (g : TokenForm xs l) : k = l :=
  ((h.alone {file := ""}).unique (g.alone _) rfl).2.2

/-- A competing comment opener or directive is always strictly longer. -/
theorem SkipStart.wins {xs ys cs k} (h : SkipStart xs) (hf : TokenForm ys k)
    (hx : xs <+: cs) (hy : ys <+: cs) : ys <+: xs ∧ ys.length < xs.length :=
  Proofs.Logic.Lem.Surface.Lexer.skip_wins h hf hx hy

theorem partition_iff {p g cs ts} : Partition p g cs ts ↔ ScanSyntax p g cs (.ok ts) :=
  Proofs.Logic.Lem.Surface.Lexer.partition_iff

theorem Partition.unique {p g cs ts us} (h : Partition p g cs ts) (hs : Partition p g cs us) : ts = us :=
  Except.ok.inj (ScanSyntax.unique (partition_iff.mp h) (partition_iff.mp hs))

/-- Exact acceptance and construction of all located tokens, gaps and EOF. -/
theorem tokenize_ok_iff {filename source ts} :
    tokenize filename source = .ok ts ↔ Partition {file := filename} .adjacent source.toList ts.toList :=
  tokenize_iff.trans partition_iff.symm

/-- Reading the physical spelling in isolation reproduces the whole payload.
Locations and gaps restart in the supplied file. -/
theorem TokenForm.tokenize {xs k} (h : TokenForm xs k) (filename : String) :
    let p := {file := filename : Position}
    let q := after p xs
    tokenize filename (String.ofList xs) = .ok #[⟨k, ⟨p, q⟩, .adjacent⟩, ⟨.eof, ⟨q, q⟩, .adjacent⟩] := by
  apply tokenize_ok_iff.mpr
  simpa using Partition.token (p := {file := filename}) (g := .adjacent) (rest := []) h
    (fun _ hp _ => by simpa using hp) .eof

/-- Includes the actual suffix and byte range for comparison with other matches. -/
theorem Partition.lexeme {filename} {source : String} {ts t}
    (h : Partition {file := filename} .adjacent source.toList ts) (ht : t ∈ ts) (hk : t.kind ≠ .eof) :
    ∃ pre xs rest, source.toList = pre ++ xs ++ rest ∧ t.span.start.offset = byteSize pre ∧
      t.span.stop = after t.span.start xs ∧ Slice source t.span xs ∧ TokenForm xs t.kind ∧ Longest xs rest := by
  obtain ⟨pre, xs, rest, he, h₁, h₂, hs, hl⟩ := (partition_iff.mp h).lexeme ht hk
  exact ⟨pre, xs, rest, he, h₁, h₂, hs, lexical_iff_longest.mp hl⟩

end Silmaril.Logic.Lem.Surface.Lexer
