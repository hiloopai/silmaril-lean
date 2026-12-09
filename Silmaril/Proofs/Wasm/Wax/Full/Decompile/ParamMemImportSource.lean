module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportSource.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemImportSource

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportSource
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- Character-list form of TextSeg, to expose the next character at each fixed token. -/
private def Seg (cs : List Char) (ks : List Token) : Prop :=
  ∀ (src : LexSource) (pre post : List Char), src.chars.toList = pre ++ cs ++ post →
    ∃ n, RunSeg src pre.length (pre.length + cs.length) n ks

private theorem prepend {xs ys : List Char} {us vs : List Token}
    (first : ∀ (src : LexSource) (pre post : List Char),
      src.chars.toList = pre ++ xs ++ (ys ++ post) →
      ∃ n, RunSeg src pre.length (pre.length + xs.length) n us)
    (next : Seg ys vs) : Seg (xs ++ ys) (us ++ vs) := by
  intro src pre post h
  obtain ⟨n, hn⟩ := first src pre post (by simpa only [List.append_assoc] using h)
  obtain ⟨m, hm⟩ := next src (pre ++ xs) post (by simpa only [List.append_assoc] using h)
  exact ⟨_, (hn.seq hm (by simp)).congr rfl (by simp [Nat.add_assoc]) rfl rfl⟩

private theorem fixed (s : String) (t : Token) (a : Char) (as : List Char) (c : Char)
    {cs : List Char} {ks : List Token} (hs : s.toList = a :: as)
    (checks : (s, t) ∈ fixedTokens ∧ PlainStart a = true ∧
      (as ++ [c]).head?.getD c ≠ '\\' ∧ NoLonger (a :: as) c = true ∧
      IdentShort (a :: as) c = true ∧ t ≠ .eof) (next : Seg (c :: cs) ks) :
    Seg ((a :: as) ++ c :: cs) (t :: ks) := by
  obtain ⟨ht, hp, hb, hl, hi, he⟩ := checks
  refine prepend (us := [t]) ?_ next
  intro src pre post h
  exact ⟨1, RunSeg.tok (step_fixed hs ht h hp hb hl hi) (by simp) he⟩

private theorem space (c : Char) {cs : List Char} {ks : List Token}
    (h1 : c ≠ ' ') (h2 : c ≠ '\t') (next : Seg (c :: cs) ks) : Seg (' ' :: c :: cs) ks := by
  refine prepend (xs := [' ']) (us := []) ?_ next
  intro src pre post h
  exact ⟨1, RunSeg.skip (step_spaces (n := 1) (by decide) h h1 h2) (by simp)⟩

private theorem literal (bs : List UInt8) {cs : List Char} {ks : List Token}
    (next : Seg cs ks) : Seg ('"' :: (StringLit.body bs ++ '"' :: cs)) (.string bs :: ks) := by
  have hs : Seg ((Render.stringLit bs).toList ++ cs) (.string bs :: ks) := by
    refine prepend (us := [.string bs]) ?_ next
    intro src pre post h
    simpa only [String.length_toList] using textSeg_stringLit bs src pre (cs ++ post) h
  simpa [StringLit.stringLit_toList] using hs

private theorem keyword {cs : List Char} {ks : List Token} (next : Seg (' ' :: cs) ks) :
    Seg ('i' :: 'm' :: 'p' :: 'o' :: 'r' :: 't' :: ' ' :: cs) (.import_ :: ks) :=
  fixed "import" .import_ 'i' ['m', 'p', 'o', 'r', 't'] ' ' rfl (by decide) next

private theorem textSeg (md nm : List UInt8) (x : String) (a : AddrType) (lo : UInt64)
    (hi : Option UInt64) (hx : FieldRoundTrip.IdentOk x ':' = true) :
    TextSeg (text md nm x a lo hi) (memImportSeg md nm x a lo hi).toks := by
  suffices h : Seg (text md nm x a lo hi).toList (memImportSeg md nm x a lo hi).toks by
    simpa only [Seg, TextSeg, String.length_toList] using h
  simp [text, memImportSeg, attrToks, String.toList_append, StringLit.stringLit_toList]
  apply keyword
  apply space '"' (by decide) (by decide)
  apply literal md
  apply space '#' (by decide) (by decide)
  apply fixed "#" .sharp '#' [] '[' rfl (by decide)
  apply fixed "[" .lbracket '[' [] 'i' rfl (by decide)
  apply keyword
  apply space '=' (by decide) (by decide)
  apply fixed "=" .equal '=' [] ' ' rfl (by decide)
  apply space '"' (by decide) (by decide)
  apply literal nm
  apply fixed "]" .rbracket ']' [] '\n' rfl (by decide)
  refine prepend (xs := ['\n']) (ys := (MemPlain.memText x a lo hi).toList)
    (us := []) (vs := MemPlain.memToks x a lo hi) ?_ ?_
  · intro src pre post h
    exact ⟨1, RunSeg.skip (step_newline h) (by simp)⟩
  · simpa only [Seg, TextSeg, String.length_toList] using MemPlain.textSeg_mem x a lo hi hx

theorem lex_memImport (md nm : List UInt8) (x : String) (a : AddrType) (lo : UInt64)
    (hi : Option UInt64) (hx : FieldRoundTrip.IdentOk x ':' = true) :
    ∃ ts, lex (text md nm x a lo hi).toUTF8 = .ok ts ∧
      KL ts = (memImportSeg md nm x a lo hi).toks ++ [.eof] := by
  let p : TextPiece := ⟨text md nm x a lo hi, (memImportSeg md nm x a lo hi).toks⟩
  have ha : ∀ c ∈ p.text.toList, c.toNat < 128 := by
    have hm := (MemPlain.fieldRT_mem x a lo hi hx).2.1
    simp only [p, text, String.toList_append, List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨by simp, StringLit.stringLit_ascii md⟩, by simp⟩,
      StringLit.stringLit_ascii nm⟩, by simp⟩, hm⟩
  have hj : TextPiece.joinText [p] = p.text := by simp [TextPiece.joinText]
  obtain ⟨ts, hl, hk⟩ := lex_join (ps := [p]) (by simpa [p] using textSeg md nm x a lo hi hx)
    (by rw [hj]; exact ha)
  rw [hj] at hl
  exact ⟨ts, hl, by simpa [KL, TextPiece.joinKinds, p] using hk⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemImportSource
