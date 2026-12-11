module

public import Silmaril.Logic.Lem.Surface.Lexer.Grammar.Defs
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Position
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Runs
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Literals
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Atoms
import all Silmaril.Proofs.Logic.Lem.Surface.Lexer.Scan

/-! # Exact lexemes and physical ranges in Lem source -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Lexer

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Lexer

private theorem balance_closed {xs rest n} (h : Balance rest n xs 0) (hn : 0 < n) :
    ∃ body, xs = body ++ ['*', ')'] := by
  generalize hm : 0 = m at h
  induction h with
  | nil => omega
  | enter _ ih =>
    obtain ⟨body, rfl⟩ := ih (by omega) hm
    exact ⟨'(' :: '*' :: body, rfl⟩
  | @leave n xs m h ih =>
    cases n with
    | zero => cases h; exact ⟨[], rfl⟩
    | succ =>
      obtain ⟨body, rfl⟩ := ih (by omega) hm
      exact ⟨'*' :: ')' :: body, rfl⟩
  | @text n c xs m _ _ _ ih =>
    obtain ⟨body, rfl⟩ := ih (by omega) hm
    exact ⟨c :: body, rfl⟩

private theorem lexical_spells {p xs rest k} (h : Lexical p xs rest k) : Spelling k xs := by
  cases h with
  | atom _ ha => exact atom_spells ha
  | backend => exact .backend _
  | string hb => exact .str (by simpa using hb)

private def Positioned (i : Nat) (cs : List Char) (s : Span) (R : List Char → List Char → Prop) : Prop :=
  ∃ pre xs rest, cs = pre ++ xs ++ rest ∧ xs ≠ [] ∧ s.start.offset = i + byteSize pre ∧
    s.stop = after s.start xs ∧ R xs rest

private theorem Positioned.here {xs : List Char} (hn : xs ≠ []) (p : Position) {rest R} (hr : R xs rest) :
    Positioned p.offset (xs ++ rest) ⟨p, after p xs⟩ R :=
  ⟨[], xs, rest, rfl, hn, by simp, rfl, hr⟩

private theorem Positioned.prepend {i pre cs s R} (h : Positioned (i + byteSize pre) cs s R) :
    Positioned i (pre ++ cs) s R := by
  obtain ⟨ys, xs, rest, rfl, hn, he, hs, hr⟩ := h
  exact ⟨pre ++ ys, xs, rest, by simp, hn, by simp [he, Nat.add_assoc], hs, hr⟩

private theorem fault_positioned {p cs d} (h : Fault p cs d) :
    Positioned p.offset cs d.span (fun _ _ => True) := by
  cases h with
  | @comment xs =>
    simpa using Positioned.here (xs := '(' :: '*' :: xs) (rest := []) (R := fun _ _ => True) (by simp) p trivial
  | overflow => exact .here (xs := ['#']) (by simp) _ trivial
  | invalid => exact .here (xs := [_]) (by simp) _ trivial
  | backend => exact .here (by simp) _ trivial
  | @utf8 xs ys bs rest =>
    simpa using Positioned.here (xs := '"' :: xs ++ ['"']) (rest := rest) (R := fun _ _ => True) (by simp) p trivial
  | @string xs ys bs tail d _ hd =>
    cases hd with
    | eof => exact .here (by simp) _ trivial
    | invalid => exact .prepend (.here (xs := ['\\']) (by simp) (after p ('"' :: xs)) trivial)
    | large => exact .prepend (.here (by simp) (after p ('"' :: xs)) trivial)

-- Project the stronger judgment to the existing physical partition, and
-- keep the exact lexical form (including its lookahead) for member queries.
private def LocatedResult (i : Nat) (cs : List Char) : Except Diagnostic (List Token) → Prop
  | .ok ts => Stream i cs ts ∧ ∀ t ∈ ts, t.kind ≠ .eof →
      Positioned i cs t.span (fun xs rest => Lexical t.span.start xs rest t.kind)
  | .error d => Positioned i cs d.span (fun _ _ => True)

private theorem LocatedResult.skip {i xs cs r} (h : LocatedResult (i + byteSize xs) cs r) (hx : Trivia xs) :
    LocatedResult i (xs ++ cs) r := by
  cases r with
  | error => exact Positioned.prepend h
  | ok => exact ⟨.skip hx h.1, fun t ht hk => (h.2 t ht hk).prepend⟩

private theorem located {p g cs r} (h : ScanSyntax p g cs r) : LocatedResult p.offset cs r := by
  induction h with
  | eof => exact ⟨.eof .., by simp⟩
  | fault hd => exact fault_positioned hd
  | @whitespace p g c cs _ hw _ ih =>
    have ht : Trivia [c] := by
      simp only [horizontal, Bool.or_eq_true, beq_iff_eq] at hw
      rcases hw with (rfl|rfl)|rfl
      · exact .space
      · exact .tab
      · exact .lf
    exact LocatedResult.skip ih ht
  | comment hb _ ih =>
    obtain ⟨ys, rfl⟩ := balance_closed hb (by decide)
    exact LocatedResult.skip ih (.comment ys)
  | directive hd _ _ ih =>
    cases hd with
    | @line spaces ds notes rest =>
      have hv := LocatedResult.skip ih (.directive (spaces ++ ds ++ notes))
      simpa using hv
  | @token p g xs rest k r hl _ ih =>
    cases r with
    | error => exact Positioned.prepend ih
    | ok ts =>
      have hn := lexical_ne hl
      refine ⟨.token (t := ⟨k, ⟨p, after p xs⟩, g⟩) hn (lexical_spells hl) rfl ih.1, ?_⟩
      intro t ht hk
      rcases List.mem_cons.mp ht with rfl|ht
      · exact .here hn _ hl
      · exact Positioned.prepend (ih.2 t ht hk)

theorem stream {p g cs ts} (h : ScanSyntax p g cs (.ok ts)) : Stream p.offset cs ts := (located h).1

theorem tokenize_stream {filename source ts} (h : tokenize filename source = .ok ts) :
    Stream 0 source.toList ts.toList := stream (tokenize_iff.mp h)

theorem lexeme {filename} {source : String} {ts t}
    (h : ScanSyntax {file := filename} .adjacent source.toList (.ok ts)) (ht : t ∈ ts) (hk : t.kind ≠ .eof) :
    ∃ pre xs rest, source.toList = pre ++ xs ++ rest ∧ t.span.start.offset = byteSize pre ∧
      t.span.stop = after t.span.start xs ∧ Slice source t.span xs ∧ Lexical t.span.start xs rest t.kind := by
  obtain ⟨pre, xs, rest, he, _, ha, hb, hr⟩ := (located h).2 t ht hk
  simp only [Nat.zero_add] at ha
  exact ⟨pre, xs, rest, he, ha, hb, ⟨pre, rest, he, ha, by simp [hb, after, ha]⟩, hr⟩

theorem error_slice {filename} {source : String} {d}
    (h : ScanSyntax {file := filename} .adjacent source.toList (.error d)) :
    ∃ xs, Slice source d.span xs ∧ xs ≠ [] ∧ d.span.stop = after d.span.start xs := by
  obtain ⟨pre, xs, rest, he, hn, ha, hb, _⟩ := located h
  simp only [Nat.zero_add] at ha
  exact ⟨xs, ⟨pre, rest, he, ha, by simp [hb, after, ha]⟩, hn, hb⟩

private theorem not_eof {k xs} (h : Spelling k xs) : k ≠ .eof := by
  cases h <;> intro he <;> cases he

theorem ends {i cs ts} (h : Stream i cs ts) :
    ∃ pre p g, ts = pre ++ [⟨.eof, ⟨p,p⟩, g⟩] ∧ p.offset = i + byteSize cs ∧
      ∀ t ∈ pre, t.kind ≠ .eof := by
  induction h with
  | eof p g => exact ⟨[], p, g, rfl, by simp, by simp⟩
  | skip _ _ ih => simpa [Nat.add_assoc] using ih
  | @token t xs cs ts _ hk hq _ ih =>
    obtain ⟨pre, p, g, he, ho, hn⟩ := ih
    exact ⟨t :: pre, p, g, by simp [he], by simp [ho, hq, Nat.add_assoc],
      by simpa using And.intro (not_eof hk) hn⟩

theorem length_le {i cs ts} (h : Stream i cs ts) : ts.length ≤ cs.length + 1 := by
  induction h with
  | eof => simp
  | skip _ _ ih => simp only [List.length_append]; omega
  | token hn _ _ _ ih =>
    have := List.length_pos_iff.mpr hn
    simp only [List.length_append, List.length_cons]
    omega

private theorem lower {i cs ts} (h : Stream i cs ts) :
    ∀ t ∈ ts, i ≤ t.span.start.offset := by
  induction h with
  | eof => simp
  | skip _ _ ih => intro t ht; have := ih t ht; omega
  | token _ _ hq _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Nat.le_refl _
    · have := ih t ht; omega

theorem ordered {i cs ts} (h : Stream i cs ts) :
    ts.Pairwise (fun t u => t.span.stop.offset ≤ u.span.start.offset) := by
  induction h with
  | eof => simp
  | skip _ _ ih => exact ih
  | token _ _ _ hs ih => exact .cons (lower hs) ih

private theorem split_at {i cs ts t} (h : Stream i cs ts) (ht : t ∈ ts) (hne : t.kind ≠ .eof) :
    ∃ pre xs post, cs = pre ++ xs ++ post ∧ xs ≠ [] ∧ Spelling t.kind xs ∧
      t.span.start.offset = i + byteSize pre ∧ t.span.stop.offset = i + byteSize (pre ++ xs) := by
  induction h with
  | eof => simp_all
  | @skip _ ys _ _ _ _ ih =>
    obtain ⟨pre, xs, post, rfl, hn, hk, ha, hb⟩ := ih ht
    exact ⟨ys ++ pre, xs, post, by simp, hn, hk, by simp [ha, Nat.add_assoc],
      by simp [hb, Nat.add_assoc]⟩
  | @token u ys cs ts hn hk hq _ ih =>
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨[], ys, cs, rfl, hn, hk, by simp, hq⟩
    · obtain ⟨pre, xs, post, rfl, hn', hk', ha, hb⟩ := ih ht
      exact ⟨ys ++ pre, xs, post, by simp, hn', hk', by simp [ha, hq, Nat.add_assoc],
        by simp [hb, hq, Nat.add_assoc]⟩

theorem slice {source : String} {ts t} (h : Stream 0 source.toList ts) (ht : t ∈ ts)
    (hne : t.kind ≠ .eof) : ∃ xs, Slice source t.span xs ∧ xs ≠ [] ∧ Spelling t.kind xs := by
  obtain ⟨pre, xs, post, he, hn, hk, ha, hb⟩ := split_at h ht hne
  exact ⟨xs, ⟨pre, post, he, by simpa using ha, by simpa using hb⟩, hn, hk⟩

theorem string_bytes {source : String} {ts t raw decoded} (h : Stream 0 source.toList ts)
    (ht : t ∈ ts) (hk : t.kind = .literal (.str raw decoded)) :
    ∃ xs, Slice source t.span ('"' :: xs ++ ['"']) ∧
      StringBody xs raw.toList (Literal.stringBytes decoded) ∧
      readStringBytes? (String.ofList xs) = some decoded.toUTF8 ∧
      readStringBytes? raw = some decoded.toUTF8 := by
  obtain ⟨xs, hx, _, hs⟩ := slice h ht (by simp [hk])
  rw [hk] at hs
  cases hs with
  | str hd =>
    exact ⟨_, hx, hd, readStringBytes?_iff.mpr ⟨_, by rwa [String.toList_ofList]⟩,
      readStringBytes?_iff.mpr ⟨_, spliced hd⟩⟩

theorem extract {source s xs} (h : Slice source s xs) :
    source.toByteArray.extract s.start.offset s.stop.offset = (String.ofList xs).toByteArray := by
  obtain ⟨pre, post, he, ha, hb⟩ := h
  rw [← String.ofList_toList (s := source), he, ha, hb]
  simp only [byteSize, String.ofList_append, String.toByteArray_append, String.utf8ByteSize]
  rw [ByteArray.extract_append_size_left, ByteArray.extract_append_eq_right rfl]
  exact ByteArray.size_append

theorem bounds {source s xs} (h : Slice source s xs) (hn : xs ≠ []) :
    s.start.offset < s.stop.offset ∧ s.stop.offset ≤ source.utf8ByteSize := by
  obtain ⟨pre, post, he, ha, hb⟩ := h
  have := List.length_pos_iff.mpr hn
  have := length_le_size xs
  have he' : source.utf8ByteSize = byteSize (pre ++ xs ++ post) := by simp [← he, byteSize]
  simp only [ha, hb, he', size_app]
  omega

theorem tokenize_error {filename source d} (h : tokenize filename source = .error d) :
    d.span.start.offset < d.span.stop.offset ∧ d.span.stop.offset ≤ source.utf8ByteSize := by
  obtain ⟨xs, hs, hn, _⟩ := error_slice (tokenize_iff.mp h)
  exact bounds hs hn

theorem scalars {source s xs} (h : Slice source s xs) :
    ∃ i j, i ≤ j ∧ j ≤ source.toList.length ∧ xs = (source.toList.take j).drop i ∧
      s.start.offset = byteSize (source.toList.take i) ∧ s.stop.offset = byteSize (source.toList.take j) := by
  obtain ⟨pre, post, he, ha, hb⟩ := h
  refine ⟨pre.length, (pre ++ xs).length, by simp, by simp [he], ?_⟩
  have hp : pre <+: source.toList := ⟨xs ++ post, by simp [he]⟩
  have hq : pre ++ xs <+: source.toList := ⟨post, he.symm⟩
  rw [← List.prefix_iff_eq_take.mp hq, ← List.prefix_iff_eq_take.mp hp, List.drop_left]
  exact ⟨rfl, ha, hb⟩

theorem between {source a b xs ys} (ha : Slice source a xs) (hb : Slice source b ys)
    (hlt : a.start.offset < b.stop.offset) : ∃ zs, Slice source ⟨a.start, b.stop⟩ zs ∧ zs ≠ [] := by
  obtain ⟨pre, tail, he, hi, _⟩ := ha
  obtain ⟨head, post, hf, _, hj⟩ := hb
  have hp : pre <+: source.toList := ⟨xs ++ tail, by simp [he]⟩
  have hq : head ++ ys <+: source.toList := ⟨post, hf.symm⟩
  rcases List.prefix_or_prefix_of_prefix hp hq with ⟨zs, hz⟩ | ⟨zs, hz⟩
  · rw [← hz] at hf hj
    exact ⟨zs, ⟨pre, post, hf, hi, hj⟩, by rintro rfl; simp at hj; omega⟩
  · rw [← hz, size_app] at hi
    omega

end Silmaril.Proofs.Logic.Lem.Surface.Lexer
