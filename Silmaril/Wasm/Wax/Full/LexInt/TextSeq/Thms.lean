module

public import Silmaril.Wasm.Wax.Full.LexInt.TextSeq.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.RunSeg.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.StringLit.Thms
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.TextSeq

/-! # Composing context-free lexer segments

Every module-level lexer theorem on main re-chains `RunSeg` over its own fixed field list. This
topic does the chaining once, for any list of `TextPiece`s whose texts are `TextSeg`s, i.e. are
lexed the same way wherever they occur:

* `seg_join`: inside any source, at any position and with anything after, the concatenated text
  is a `RunSeg` to the concatenated kinds.
* `run_join`: when the source's scalars are exactly the concatenation, production `Lex.run` from
  scalar `0`, with enough fuel, ends with tokens whose kinds are `joinKinds ps ++ [.eof]`.

* `lex_join`: production `lex` of the UTF-8 bytes of an ASCII concatenation succeeds, with
  kinds `joinKinds ps ++ [.eof]`. The fuel `lex` supplies (`scalars + 2`) is enough, since every
  segment step consumes a scalar.
* `textSeg_stringLit`: a first instance. The rendered string literal `Render.stringLit bytes`
  is a `TextSeg` to `[.string bytes]`.

**Scope.** Composition only. The per-field `TextSeg` instances (import, global and function field
texts) need identifier and keyword step lemmas from the lexer lane, and are not proved here. Non-ASCII
input is not covered by `lex_join`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full

/-- **Concatenated segments**, anywhere in a source. -/
theorem seg_join {src : LexSource} (ps : List TextPiece) (pre rest : List Char)
    (hs : ∀ p ∈ ps, TextSeg p.text p.kinds)
    (hX : src.chars.toList = pre ++ (TextPiece.joinText ps).toList ++ rest) :
    ∃ n, RunSeg src pre.length (pre.length + (TextPiece.joinText ps).length) n
      (TextPiece.joinKinds ps) :=
  Proofs.Wasm.Wax.Full.LexInt.TextSeq.seg_join ps pre rest hs hX

/-- A concatenation of text segments is itself a text segment. -/
theorem textSeg_join (ps : List TextPiece) (hs : ∀ p ∈ ps, TextSeg p.text p.kinds) :
    TextSeg (TextPiece.joinText ps) (TextPiece.joinKinds ps) :=
  fun _ pre rest hX => seg_join ps pre rest hs hX

/-- **The whole run** over a source that is exactly the concatenation. -/
theorem run_join {src : LexSource} {ps : List TextPiece}
    (hs : ∀ p ∈ ps, TextSeg p.text p.kinds)
    (hX : src.chars.toList = (TextPiece.joinText ps).toList) :
    ∃ n, ∀ f, ∃ ts : Array LToken, Lex.run src (f + 1 + n) 0 #[] = .ok ts ∧
      ts.toList.map (·.tok) = TextPiece.joinKinds ps ++ [.eof] :=
  Proofs.Wasm.Wax.Full.LexInt.TextSeq.run_join hs hX

/-- **Production `lex`** of an ASCII concatenation of text segments. -/
theorem lex_join {ps : List TextPiece} (hs : ∀ p ∈ ps, TextSeg p.text p.kinds)
    (ha : ∀ c ∈ (TextPiece.joinText ps).toList, c.toNat < 128) :
    ∃ ts : Array LToken, lex (TextPiece.joinText ps).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = TextPiece.joinKinds ps ++ [.eof] :=
  Proofs.Wasm.Wax.Full.LexInt.TextSeq.lex_join hs ha

/-- The rendered string literal is a context-free segment. -/
theorem textSeg_stringLit (bytes : List UInt8) :
    TextSeg (Render.stringLit bytes) [.string bytes] := by
  intro src pre rest h
  refine ⟨1, RunSeg.tok (StringLit.step_stringLit bytes h) ?_ (by simp)⟩
  rw [StringLit.stringLit_length]; omega

end Silmaril.Wasm.Wax.Full.LexInt
