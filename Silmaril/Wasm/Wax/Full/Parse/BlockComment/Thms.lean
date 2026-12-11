module

public import Silmaril.Wasm.Wax.Full.Parse.BlockComment.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Parse.BlockComment.Scan
import Silmaril.Proofs.Wasm.Wax.Full.Parse.BlockComment.Rule
import Silmaril.Proofs.Wasm.Wax.Full.Parse.BlockComment.Step
import Silmaril.Proofs.Wasm.Wax.Full.Parse.BlockComment.Source

/-! # Block comments from the scanner to located fields

Use `Steps.block` between any two token steps, including at the beginning or
just before EOF. The other steps and the EOF rule are local obligations on
the unchanged scalar array. `LexInt.Steps.end_rule` discharges the latter.
The byte entry points require well-formed UTF-8. Decoding precedes scanning,
so a malformed byte anywhere can preempt a comment diagnostic.
-/

public section

namespace Silmaril.Wasm.Wax.Full.Parse.BlockComment

open Silmaril.Wasm.Wax.Full.Parse.Fields

variable {src : LexSource} {i j d : Nat} {part tail rest cs : List Char}
  {xs : List LToken} {b : ByteArray} {s : String} {G : Grammar} {fs : Module Loc}

/-- The matching outer close is consumed. The suffix can start with any scalar. -/
theorem scan_iff (start : Nat) (hi : i ≤ src.chars.size) :
    Lex.comment src start i (d+1) = .ok j ↔
      ∃ part tail, Closes d part ∧ src.chars.toList.drop i = part ++ tail ∧
        j = i + part.length :=
  Proofs.Wasm.Wax.Full.Parse.BlockComment.scan_iff start hi

/-- Failure is exactly exhaustion without a complete prefix. The scanner
points at the empty range at EOF, even for an unclosed nested level. -/
theorem error_iff (start : Nat) (hi : i ≤ src.chars.size) :
    Lex.comment src start i (d+1) = src.err src.chars.size src.chars.size "Malformed comment." ↔
      ¬ ∃ part tail, Closes d part ∧ src.chars.toList.drop i = part ++ tail :=
  Proofs.Wasm.Wax.Full.Parse.BlockComment.error_iff start hi

theorem best {a : Array Char} (h : a[i]? = some '/') (k : a[i+1]? = some '*') :
    Lex.best a i = some (.blockComment,2) :=
  Proofs.Wasm.Wax.Full.Parse.BlockComment.best h k

theorem step (g : Closes 0 part)
    (h : src.chars.toList.drop i = '/' :: '*' :: (part ++ tail)) :
    Lex.step src i = .ok (none, i+2+part.length) :=
  Proofs.Wasm.Wax.Full.Parse.BlockComment.step g h

theorem malformed (h : src.chars.toList.drop i = '/' :: '*' :: rest)
    (bad : ¬ ∃ part tail, Closes 0 part ∧ rest = part ++ tail) :
    Lex.step src i = src.err src.chars.size src.chars.size "Malformed comment." :=
  Proofs.Wasm.Wax.Full.Parse.BlockComment.malformed h bad

/-- The resumed scalar cursor, half-open UTF-8 byte range and all remaining
absolute byte offsets, including when the comment ends the file. -/
theorem located (pre tail : List Char) (g : Closes 0 part) :
    let src := source (pre ++ '/' :: '*' :: (part ++ tail))
    let j := pre.length + 2 + part.length
    let start := (pre.flatMap String.utf8EncodeChar).length
    let stop := start + 2 + (part.flatMap String.utf8EncodeChar).length
    Lex.step src pre.length = .ok (none, j) ∧ src.loc pre.length j = ⟨start, stop⟩ ∧
      src.chars.toList.drop j = tail ∧ src.offsets.toList.drop j = (indexed stop tail).map Prod.snd :=
  Proofs.Wasm.Wax.Full.Parse.BlockComment.located pre tail g

theorem Steps.block (g : Closes 0 part)
    (h : src.chars.toList.drop i = '/' :: '*' :: (part ++ tail))
    (more : Steps src (i+2+part.length) j xs) : Steps src i j xs :=
  .skip (by omega) (step g h) more

/-- Compose independently checked stretches without rebasing token locations. -/
theorem Steps.append {k : Nat} {ys : List LToken} (left : Steps src i j xs)
    (right : Steps src j k ys) : Steps src i k (xs ++ ys) :=
  Proofs.Wasm.Wax.Full.Parse.BlockComment.append left right

theorem lex_eq (h : b.data.toList = cs.flatMap String.utf8EncodeChar)
    (steps : Steps (source cs) 0 cs.length xs)
    (eof : Lex.best cs.toArray cs.length = some (.eof,0)) :
    lex b = .ok (xs ++ [LToken.mk .eof ⟨b.size,b.size⟩]).toArray :=
  Proofs.Wasm.Wax.Full.Parse.BlockComment.lex_eq h steps eof

theorem parseBytes_eq (law : Implements G) (h : b.data.toList = cs.flatMap String.utf8EncodeChar)
    (steps : Steps (source cs) 0 cs.length xs)
    (eof : Lex.best cs.toArray cs.length = some (.eof,0)) (g : Body G xs fs) :
    parseBytes b = .ok fs := by
  simp only [parseBytes, lex_eq h steps eof]
  exact parseTokens_eq law g (l := ⟨b.size,b.size⟩) (by simp)

theorem parseString_eq (law : Implements G) (steps : Steps (source s.toList) 0 s.toList.length xs)
    (eof : Lex.best s.toList.toArray s.toList.length = some (.eof,0)) (g : Body G xs fs) :
    parseString s = .ok fs :=
  parseBytes_eq law (bytes s) steps eof g

theorem lex_error (h : b.data.toList = cs.flatMap String.utf8EncodeChar)
    (steps : Steps (source cs) 0 i xs) (openAt : cs.drop i = '/' :: '*' :: rest)
    (bad : ¬ ∃ part tail, Closes 0 part ∧ rest = part ++ tail) :
    lex b = .error ⟨⟨b.size,b.size⟩, "Malformed comment."⟩ :=
  Proofs.Wasm.Wax.Full.Parse.BlockComment.lex_error h steps openAt bad

theorem parseBytes_error (h : b.data.toList = cs.flatMap String.utf8EncodeChar)
    (steps : Steps (source cs) 0 i xs) (openAt : cs.drop i = '/' :: '*' :: rest)
    (bad : ¬ ∃ part tail, Closes 0 part ∧ rest = part ++ tail) :
    parseBytes b = .error ⟨⟨b.size,b.size⟩, "Malformed comment."⟩ := by
  simp only [parseBytes, lex_error h steps openAt bad]

theorem parseString_error (steps : Steps (source s.toList) 0 i xs)
    (openAt : s.toList.drop i = '/' :: '*' :: rest)
    (bad : ¬ ∃ part tail, Closes 0 part ∧ rest = part ++ tail) :
    parseString s = .error ⟨⟨s.toUTF8.size,s.toUTF8.size⟩, "Malformed comment."⟩ :=
  parseBytes_error (bytes s) steps openAt bad

end Silmaril.Wasm.Wax.Full.Parse.BlockComment
