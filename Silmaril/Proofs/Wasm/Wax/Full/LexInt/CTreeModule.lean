module

public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.CTree
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule
public import Silmaril.Wasm.Wax.Full.LexInt.CTreeModule.Defs

@[expose] public section

/-! # Proofs: lex the constant-tree module

The run is built the same way as `OpTreeModule.lex_treeText`:

* the shared 54-step prefix segment `OpTreeModule.seg_prefix`. Its boundary only needs the body's
  first scalar to be neither a space nor a tab, which `CTree.text_head` and `CTree.head_ne` give;
* `CTree.seg_ctree` at statement level, followed by `;`;
* the `;` `}` tail (`ManyConst.seg_D`);
* `eof` (`RunSeg.finish`).

The ASCII decoding bridge is `StringLit.decode_ascii`. The text is ASCII because every piece is
(`ctreeText_ascii`).
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.CTreeModule

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs.DU
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule
  (seg_prefix modPrefix_length prefixKinds localName_zero localName_one opText_ascii)

/-- Every scalar is ASCII. -/
def AsciiL (l : List Char) : Prop := ∀ c ∈ l, c.toNat < 128

theorem asciiL_append {l m : List Char} (hl : AsciiL l) (hm : AsciiL m) : AsciiL (l ++ m) :=
  fun c hc => (List.mem_append.mp hc).elim (hl c) (hm c)

theorem asciiL_cons {c : Char} {l : List Char} (hc : c.toNat < 128) (hl : AsciiL l) :
    AsciiL (c :: l) := fun d hd => (List.mem_cons.mp hd).elim (fun e => e ▸ hc) (hl d)

theorem asciiL_lit {l : List Char} (h : l.all (fun c => decide (c.toNat < 128)) = true) :
    AsciiL l := fun c hc => by simpa using List.all_eq_true.mp h c hc

theorem signedChars_ascii {w : Nat} (b : BitVec w) : AsciiL (signedChars b) := by
  have hds := decRun_toString b.toInt.natAbs
  have hd : AsciiL (litDigits b).toList := fun c hc => ConstLex.digit_ascii (hds.2 c hc)
  unfold signedChars
  cases litNeg b
  · simpa using hd
  · exact asciiL_append (asciiL_lit (by decide)) hd

theorem leafText_ascii : ∀ (t : Silmaril.Wasm.IntType) (p : Nat) (b : BitVec t.width),
    AsciiL (leafText t p b)
  | .i32, p, b => by
    show AsciiL (if leafParen .i32 p b then '(' :: (signedChars b ++ [')']) else signedChars b)
    split
    · exact asciiL_cons (by decide) (asciiL_append (signedChars_ascii b) (asciiL_lit (by decide)))
    · exact signedChars_ascii b
  | .i64, _, b =>
    asciiL_cons (by decide) (asciiL_append (signedChars_ascii b) (asciiL_lit (by decide)))

theorem recvText_ascii : ∀ (t : Silmaril.Wasm.IntType) (b : BitVec t.width),
    AsciiL (recvText t b)
  | .i32, b =>
    asciiL_cons (by decide) (asciiL_append (signedChars_ascii b) (asciiL_lit (by decide)))
  | .i64, b => leafText_ascii .i64 Render.pPostfix b

theorem text_ascii {t : Silmaril.Wasm.IntType} : ∀ (c : CTree t) (p : Nat), AsciiL (c.text p)
  | .param k, p => asciiL_lit (opText_ascii p (.param k))
  | .lit b, p => leafText_ascii t p b
  | .bin o a b, p => by
    have hrot : AsciiL (rotName o).toList := by
      obtain ⟨x, hx, hxv⟩ := Proofs.Wasm.Wax.Full.LexInt.OpTree.rotName_toList (o := o)
      rw [hx]; rcases hxv with rfl | rfl <;> exact asciiL_lit (by decide)
    have hs : AsciiL (binSpell o).toList := by
      apply asciiL_lit
      cases o <;> (try (rename_i s; cases s)) <;> decide
    have hrecv : AsciiL (match a.lit? with
        | some c => recvText t c
        | none => a.text Render.pPostfix) := by
      split
      · exact recvText_ascii t _
      · exact text_ascii a _
    have ha := text_ascii a (binLvl o)
    have hb := text_ascii b (binLvl o + 1)
    have hb2 := text_ascii b Render.pAssign
    have hbody : AsciiL (if isRot o then
        (match a.lit? with
          | some c => recvText t c
          | none => a.text Render.pPostfix) ++ '.' :: (rotName o).toList ++ '(' ::
            b.text Render.pAssign ++ [')']
        else a.text (binLvl o) ++ ' ' :: (binSpell o).toList ++ ' ' :: b.text (binLvl o + 1)) := by
      split
      · exact asciiL_append (asciiL_append (asciiL_append hrecv (asciiL_cons (by decide) hrot))
          (asciiL_cons (by decide) hb2)) (asciiL_lit (by decide))
      · exact asciiL_append (asciiL_append ha (asciiL_cons (by decide) hs))
          (asciiL_cons (by decide) hb)
    show AsciiL (if binLvl o < p then '(' :: (_ ++ [')']) else _)
    split
    · exact asciiL_cons (by decide) (asciiL_append hbody (asciiL_lit (by decide)))
    · exact hbody

theorem ctreeText_ascii (t : Silmaril.Wasm.IntType) (c : CTree t) :
    ascii (ctreeText t c) = true := by
  have hp : AsciiL (modPrefix t).toList := asciiL_lit (by cases t <;> decide)
  have h := asciiL_append (asciiL_append hp (text_ascii c Render.pStmt))
    (asciiL_lit (l := ";\n}\n".toList) (by decide))
  exact List.all_eq_true.mpr fun c hc => by simpa using h c hc

theorem run_bytes' : "run".toUTF8.toList = [114, 117, 110] := by with_unfolding_all decide

/-- **The lexer reads the constant-tree module as `ctreeModKinds`.** -/
theorem lex_ctreeText (t : Silmaril.Wasm.IntType) (c : CTree t) :
    ∃ ts, lex (String.ofList (ctreeText t c)).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = ctreeModKinds t c := by
  have ha : ascii (String.ofList (ctreeText t c)).toList = true := by
    rw [String.toList_ofList]; exact ctreeText_ascii t c
  obtain ⟨d, hdec, hX, -⟩ := Proofs.Wasm.Wax.Full.LexInt.StringLit.decode_ascii ha
  rw [String.toList_ofList] at hX
  have hdsize : d.size = (ctreeText t c).length := by rw [← hX]; simp
  simp only [lex, hdec, bind, Except.bind]
  generalize (⟨d.map (·.1), d.map (·.2), (String.ofList (ctreeText t c)).toUTF8.size⟩ :
    LexSource) = src at hX ⊢
  obtain ⟨x0, r, hx0, hxv⟩ := Proofs.Wasm.Wax.Full.LexInt.CTree.text_head c Render.pStmt
  have hne := Proofs.Wasm.Wax.Full.LexInt.CTree.head_ne hxv
  have s1 := seg_prefix (src := src) t (x0 := x0) (X := r ++ ";\n}\n".toList) (by
    rw [hX, ctreeText, hx0]; simp) hne.1 hne.2.1
  obtain ⟨n2, s2⟩ := Proofs.Wasm.Wax.Full.LexInt.CTree.seg_ctree c Render.pStmt (src := src)
    (pre := (modPrefix t).toList) (post := "\n}\n".toList) (ch := ';') (by
      rw [hX, ctreeText]; simp) ⟨.inr (.inr (.inr rfl)), fun e => absurd e (by decide)⟩
  have s3 := ManyConst.seg_D (src := src) (pre := (modPrefix t).toList ++ c.text Render.pStmt)
    (X := []) (by rw [hX, ctreeText]; simp [ManyConst.FD])
  have s := RunSeg.seq (RunSeg.seq s1 s2 (modPrefix_length t).symm) s3 (by simp)
  have hsize : ((modPrefix t).toList ++ c.text Render.pStmt).length + 4 = src.chars.size := by
    rw [← Array.length_toList, hX, ctreeText]; simp; omega
  have hcat : ((modPrefix t).toList ++ c.text Render.pStmt).length =
      (modPrefix t).toList.length + (c.text Render.pStmt).length := List.length_append
  have hlen : (ctreeText t c).length =
      (modPrefix t).toList.length + (c.text Render.pStmt).length + 4 := by
    simp [ctreeText]; omega
  have hle := s.1
  obtain ⟨ts, hrun, hts⟩ := RunSeg.finish s hsize ((ctreeText t c).length + 1 - (54 + n2 + 4))
  rw [hdsize, show (ctreeText t c).length + 2 =
    ((ctreeText t c).length + 1 - (54 + n2 + 4)) + 1 + (54 + n2 + 4) by
      rw [modPrefix_length] at hlen hcat; omega]
  refine ⟨ts, hrun, ?_⟩
  rw [hts]
  cases t <;>
    simp [prefixKinds, ctreeModKinds, tyName, funcName_zero, localName_zero, localName_one] <;>
    with_unfolding_all decide

/-- On constant-free trees the module token model is `treeKinds`. -/
theorem ctreeModKinds_toC (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ctreeModKinds t e.toC = treeKinds t e := by
  have hk := Proofs.Wasm.Wax.Full.LexInt.CTree.kinds_toC (t := t) e Render.pStmt
  have h0 : e.kinds Render.pStmt = e.kinds 0 := by
    cases e with
    | param => rfl
    | bin o _ _ =>
      have := OpTreeModule.binLvl_ge o
      have h1 : ¬ binLvl o < Render.pStmt := by simp [Render.pStmt]; omega
      have h2 : ¬ binLvl o < 0 := by omega
      simp only [OpTree.kinds, h1, h2, ↓reduceIte]
  simp only [ctreeModKinds, treeKinds, hk, h0, Decompile.Convert.funcName,
    Decompile.Convert.localName]

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.CTreeModule
