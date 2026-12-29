module

public import Silmaril.Wasm.Wax.Full.Parse.Fields.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Parse.Fields.Grammar
import Silmaril.Proofs.Wasm.Wax.Full.Parse.Fields.Quoted
import Silmaril.Proofs.Wasm.Wax.Full.Parse.Fields.Utf8
import Silmaril.Proofs.Wasm.Wax.Full.Parse.Fields.Lex

/-! # Parsing located Full Wax field lists

`parseString_eq simple` and `parseBytes_eq simple` cover arbitrary nesting of
identifier-guarded conditionals with aliases and name-only module annotations.
Use `withLiterals simple` to include string and character values. Supply another
`Implements` proof to change the plain productions. The remaining source obligations
are local longest-match choices, identifier checks and literal spelling and
escape conditions in `Lexemes`. Decoding and the parser's internal iteration
bounds are proved here. No location erasure.
-/

public section

namespace Silmaril.Wasm.Wax.Full.Parse.Fields

variable {cs : List Char} {b : ByteArray} {xs : List LToken} {fs : Module Loc} {G : Grammar}

theorem simple : Implements Simple := Proofs.Wasm.Wax.Full.Parse.Fields.simple

/-- Use with `parseBytes_eq` or `parseString_eq` to mix quoted annotations
with any implemented field grammar, also inside either conditional branch. -/
theorem withLiterals (law : Implements G) : Implements (WithLiterals G) :=
  Proofs.Wasm.Wax.Full.Parse.Fields.withLiterals law

/-- The production string scanner appends exactly the specified bytes and
stops immediately after the closing quote, whatever the initial buffer. -/
theorem StringBody.scan {src : LexSource} {i j : Nat} {bs : List UInt8}
    (h : StringBody src.chars i j bs) (acc : Array UInt8) :
    Lex.string src i acc = .ok (acc ++ bs.toArray, j) :=
  Proofs.Wasm.Wax.Full.Parse.Fields.stringBody h acc

/-- Conversely every successful string scan has a derivation, with the
same payload and end cursor. Set `acc := #[]` for a freshly opened literal. -/
theorem StringBody.scan_iff {src : LexSource} {i j : Nat} {bs : List UInt8} (acc : Array UInt8) :
    Lex.string src i acc = .ok (acc ++ bs.toArray, j) ↔ StringBody src.chars i j bs :=
  Proofs.Wasm.Wax.Full.Parse.Fields.scan_iff acc

theorem Quoted.step {src : LexSource} {i j : Nat} {t : Token}
    (h : Quoted src.chars i j t) :
    Lex.step src i = .ok (some ⟨t,src.loc i j⟩, j) :=
  Proofs.Wasm.Wax.Full.Parse.Fields.quoted h

/-- A scalar window has the byte span of its source spelling, independent of
the number of bytes in the token payload. This includes a window ending at EOF. -/
theorem loc (pre literal post : List Char) :
    (source (pre ++ literal ++ post)).loc pre.length (pre.length + literal.length) =
      ⟨(pre.flatMap String.utf8EncodeChar).length,
        (pre.flatMap String.utf8EncodeChar).length + (literal.flatMap String.utf8EncodeChar).length⟩ :=
  Proofs.Wasm.Wax.Full.Parse.Fields.loc pre literal post

/-- The production decoder agrees with standard UTF-8, including all byte offsets. -/
theorem decode_eq (h : b.data.toList = cs.flatMap String.utf8EncodeChar) :
    decodeUtf8 b = .ok (indexed 0 cs).toArray :=
  Proofs.Wasm.Wax.Full.Parse.Fields.decode h

theorem bytes (s : String) : s.toUTF8.data.toList = s.toList.flatMap String.utf8EncodeChar := by
  simpa [String.toUTF8, List.utf8Encode] using congrArg (fun b : ByteArray => b.data.toList)
    (String.toByteArray_ofList (l := s.toList))

theorem decodeString_eq (s : String) : decodeUtf8 s.toUTF8 = .ok (indexed 0 s.toList).toArray :=
  decode_eq (bytes s)

/-- All and only standard UTF-8 encodings succeed, with exact scalar offsets. -/
theorem decode_iff {out : Array (Char × Nat)} :
    decodeUtf8 b = .ok out ↔ ∃ s : String, b = s.toUTF8 ∧ out = (indexed 0 s.toList).toArray := by
  refine ⟨fun h => ?_, fun ⟨s, hb, ho⟩ => hb ▸ ho ▸ decodeString_eq s⟩
  obtain ⟨s, rfl⟩ := Proofs.Wasm.Wax.Full.Parse.Fields.encoded h
  exact ⟨s, rfl, Except.ok.inj (h.symm.trans (decodeString_eq s))⟩

/-- Byte inputs add no successful lexical cases beyond strings. Locations are unchanged. -/
theorem lex_iff {ts : Array LToken} :
    lex b = .ok ts ↔ ∃ s : String, b = s.toUTF8 ∧ lexString s = .ok ts :=
  Proofs.Wasm.Wax.Full.Parse.Fields.lex_iff

theorem lex_eq (h : b.data.toList = cs.flatMap String.utf8EncodeChar)
    (g : Lexemes (source cs) 0 xs) :
    lex b = .ok (xs ++ [LToken.mk .eof ⟨b.size,b.size⟩]).toArray :=
  Proofs.Wasm.Wax.Full.Parse.Fields.lex_eq h g

/-- The first non-field token after a complete body decides the result.
At top level an unmatched closing brace, for instance, fails at that brace. -/
theorem boundary (law : Implements G) (g : Body G xs fs) {ts : Array LToken}
    {t : LToken} {rest : List LToken} (h : ts.toList = xs ++ t :: rest)
    (hsemi : t.tok ≠ .semi) (hstart : startsField? t.tok = false) :
    parseTokens ts = if t.tok = .eof then .ok fs else
      .error ⟨t.loc, "Expecting a module field or the end of the file."⟩ :=
  Proofs.Wasm.Wax.Full.Parse.Fields.boundary law g h hsemi hstart

theorem parseTokens_eq (law : Implements G) (g : Body G xs fs) {ts : Array LToken} {l : Loc}
    (h : ts.toList = xs ++ [LToken.mk .eof l]) : parseTokens ts = .ok fs :=
  boundary law g h (by simp) rfl

theorem parseBytes_eq (law : Implements G) (h : b.data.toList = cs.flatMap String.utf8EncodeChar)
    (tokens : Lexemes (source cs) 0 xs) (g : Body G xs fs) : parseBytes b = .ok fs := by
  simp only [parseBytes, lex_eq h tokens]
  exact parseTokens_eq law g (l := ⟨b.size,b.size⟩) (by simp)

theorem parseString_eq (law : Implements G) {s : String}
    (tokens : Lexemes (source s.toList) 0 xs) (g : Body G xs fs) : parseString s = .ok fs :=
  parseBytes_eq law (bytes s) tokens g

/-- Concatenate independently derived bodies at their original byte offsets. -/
theorem Body.append {ys : List LToken} {gs : Module Loc}
    (h : Body G xs fs) (k : Body G ys gs) : Body G (xs ++ ys) (fs ++ gs) :=
  Proofs.Wasm.Wax.Full.Parse.Fields.append h k

/-- Exact error span after a valid body, even with further lexable input. -/
theorem unexpected (law : Implements G) (g : Body G xs fs) {t : LToken} {rest : List LToken}
    (h : b.data.toList = cs.flatMap String.utf8EncodeChar)
    (tokens : Lexemes (source cs) 0 (xs ++ t :: rest))
    (hsemi : t.tok ≠ .semi) (hstart : startsField? t.tok = false) (hend : t.tok ≠ .eof) :
    parseBytes b = .error ⟨t.loc, "Expecting a module field or the end of the file."⟩ :=
  Proofs.Wasm.Wax.Full.Parse.Fields.unexpected law g h tokens hsemi hstart hend

end Silmaril.Wasm.Wax.Full.Parse.Fields
