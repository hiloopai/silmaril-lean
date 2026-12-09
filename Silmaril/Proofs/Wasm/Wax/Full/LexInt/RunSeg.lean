module

public import Silmaril.Wasm.Wax.Full.LexInt.RunSeg.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.ConstLex

@[expose] public section

/-! # Proofs: composing run segments, and steps inside a concrete segment

The composition lemmas are restated in `LexInt.RunSeg.Thms`. The step lemmas below place a token
at `pre.length + k` inside a concrete text `W` (so the follower conditions of `LexInt.Steps` are
decided on `W`), and are shared by the lexer theorems of this topic. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.RunSeg

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt Silmaril.Wasm.Wax.Full.Lex
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.ConstLex Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps

section Compose

variable {src : LexSource}

theorem refl (i : Nat) : RunSeg src i i 0 [] :=
  ⟨by omega, [], rfl, fun f acc => by simp⟩

theorem trans {i j k n m : Nat} {ks ks' : List Token} (h1 : RunSeg src i j n ks)
    (h2 : RunSeg src j k m ks') : RunSeg src i k (n + m) (ks ++ ks') := by
  obtain ⟨hl1, ts, hts, hr1⟩ := h1
  obtain ⟨hl2, ts', hts', hr2⟩ := h2
  refine ⟨by omega, ts ++ ts', by simp [hts, hts'], fun f acc => ?_⟩
  rw [show f + (n + m) = (f + m) + n by omega, hr1, hr2]
  simp [Array.append_assoc]

theorem tok {i j : Nat} {lt : LToken} (hs : Lex.step src i = .ok (some lt, j)) (hij : i < j)
    (hne : lt.tok ≠ .eof) : RunSeg src i j 1 [lt.tok] :=
  ⟨by omega, [lt], rfl, fun f acc => by rw [run_tok hs hne]; rfl⟩

theorem skip {i j : Nat} (hs : Lex.step src i = .ok (none, j)) (hij : i < j) :
    RunSeg src i j 1 [] :=
  ⟨by omega, [], rfl, fun f acc => by rw [run_skip hs]; simp⟩

theorem finish {i j n : Nat} {ks : List Token} (h : RunSeg src i j n ks)
    (hend : j = src.chars.size) (f : Nat) :
    ∃ ts : Array LToken, Lex.run src (f + 1 + n) i #[] = .ok ts ∧
      ts.toList.map (·.tok) = ks ++ [.eof] := by
  obtain ⟨-, ts, hts, hr⟩ := h
  rw [hr, run_eof (step_eof' hend) rfl]
  exact ⟨_, rfl, by simp [hts]⟩

end Compose

/-! ## Steps inside a concrete segment `W` at `pre.length + k` -/

theorem len_at {pre W : List Char} {k : Nat} (hk : k ≤ W.length) :
    (pre ++ W.take k).length = pre.length + k := by
  simp [List.length_take_of_le hk]

section InSeg

variable {src : LexSource} {pre W X : List Char} (hX : src.chars.toList = pre ++ W ++ X)
include hX

theorem split_at (k : Nat) (w : List Char) (c : Char)
    (hW : W.drop k = w ++ c :: W.drop (k + w.length + 1)) :
    src.chars.toList = (pre ++ W.take k) ++ w ++ c :: (W.drop (k + w.length + 1) ++ X) := by
  rw [hX]
  conv_lhs => rw [← List.take_append_drop k W, hW]
  simp

theorem sfixed (k len : Nat) {s : String} {t : Token} {c0 c : Char} {rest : List Char}
    (hs : s.toList = c0 :: rest) (hmem : (s, t) ∈ fixedTokens)
    (hW : W.drop k = (c0 :: rest) ++ c :: W.drop (k + (c0 :: rest).length + 1))
    (hk : k ≤ W.length) (hlen : (c0 :: rest).length = len) (hp : PlainStart c0 = true)
    (hbs : (rest ++ [c]).head?.getD c ≠ '\\') (hl : NoLonger (c0 :: rest) c = true)
    (hid : IdentShort (c0 :: rest) c = true) (hne : t ≠ .eof) :
    RunSeg src (pre.length + k) (pre.length + k + len) 1 [t] := by
  have := step_fixed (src := src) hs hmem (split_at hX k _ c hW) hp hbs hl hid
  rw [len_at hk, hlen] at this
  exact RunSeg.tok this (by subst hlen; simp) hne

theorem sident (k len : Nat) (x : String) {c0 c : Char} {rest : List Char}
    (hx : x.toList = c0 :: rest)
    (hW : W.drop k = (c0 :: rest) ++ c :: W.drop (k + (c0 :: rest).length + 1))
    (hk : k ≤ W.length) (hlen : (c0 :: rest).length = len) (hp : PlainStart c0 = true)
    (hbs : (rest ++ [c]).head?.getD c ≠ '\\') (hs : idStart c0 = true)
    (hr : rest.all idCont = true) (hc : idCont c = false)
    (hascii : (c0 :: rest).all (·.toNat < 128) = true)
    (hns : x ∉ fixedTokens.map (·.1)) (hl : NoLonger (c0 :: rest) c = true) :
    RunSeg src (pre.length + k) (pre.length + k + len) 1 [.ident x] := by
  have hxs : String.ofList (c0 :: rest) = x := by rw [← hx, String.ofList_toList]
  have := step_ident' (src := src) (split_at hX k _ c hW) hp hbs hs hr hc hascii
    (by rw [hxs]; exact hns) hl
  rw [len_at hk, hlen, hxs] at this
  exact RunSeg.tok this (by subst hlen; simp) (by simp)

theorem sspaces (k n : Nat) {c : Char}
    (hW : W.drop k = List.replicate n ' ' ++ c :: W.drop (k + n + 1))
    (hk : k ≤ W.length) (hn : 0 < n) (hc1 : c ≠ ' ') (hc2 : c ≠ '\t') :
    RunSeg src (pre.length + k) (pre.length + k + n) 1 [] := by
  have := step_spaces (src := src) hn
    (split_at hX k _ c (by simpa using hW)) hc1 hc2
  rw [len_at hk] at this
  exact RunSeg.skip this (by omega)

theorem snewline (k : Nat) (hW : W.drop k = '\n' :: W.drop (k + 1)) (hk : k ≤ W.length) :
    RunSeg src (pre.length + k) (pre.length + k + 1) 1 [] := by
  have := step_newline (src := src) (pre := pre ++ W.take k) (post := W.drop (k + 1) ++ X)
    (by rw [hX]; conv_lhs => rw [← List.take_append_drop k W, hW]
        simp)
  rw [len_at hk] at this
  exact RunSeg.skip this (by omega)

/-- Trailing spaces of `W`, followed by the first scalar `c` of `X`. -/
theorem sspaces_end (k n : Nat) {c : Char} {X' : List Char} (hXc : X = c :: X')
    (hW : W.drop k = List.replicate n ' ') (hk : k ≤ W.length) (hn : 0 < n) (hc1 : c ≠ ' ')
    (hc2 : c ≠ '\t') : RunSeg src (pre.length + k) (pre.length + k + n) 1 [] := by
  have := step_spaces (src := src) (pre := pre ++ W.take k) (post := X') hn
    (by rw [hX, hXc]; conv_lhs => rw [← List.take_append_drop k W, hW]
        simp) hc1 hc2
  rw [len_at hk] at this
  exact RunSeg.skip this (by omega)

theorem sstring (k len : Nat) {d : Char} {ds : List Char} {bytes : List UInt8}
    (hW : W.drop k = ['"'] ++ (d :: ds) ++ '"' :: W.drop (k + (d :: ds).length + 2))
    (hk : k ≤ W.length) (hlen : (d :: ds).length + 2 = len)
    (hall : (d :: ds).all isStringChar = true) (hbytes : (d :: ds).flatMap utf8Bytes = bytes) :
    RunSeg src (pre.length + k) (pre.length + k + len) 1 [.string bytes] := by
  have hsplit : src.chars.toList = (pre ++ W.take k) ++ ['"'] ++ (d :: ds) ++ '"' ::
      (W.drop (k + (d :: ds).length + 2) ++ X) := by
    rw [hX]
    conv_lhs => rw [← List.take_append_drop k W, hW]
    simp
  have := step_string (src := src) hsplit hall
  rw [len_at hk, hbytes, Nat.add_assoc (pre.length + k), hlen] at this
  exact tok this (by omega) (by simp)

end InSeg

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.RunSeg
