module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreeLex
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreeRender
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.CTreeModule
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreeParse.Thms

@[expose] public section

/-! # Proofs: one rendered constant tree with direct calls, read back

* `text_ascii`: the text is ASCII, so production `decodeUtf8` maps scalars to bytes one to one
  (`StringLit.decode_ascii`).
* `lex_text`: production `lex` of the text, then `;` and a newline, is the run segment
  `seg_ktree` (follower `;`), then `;` and the newline, then the end of input (`RunSeg.finish`).
* `readback`: with `render_ktree` and `KTreeParse.expr_ktreeKinds` (follower `;`, which stops
  at every level).
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreeRead

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs.DU
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.CTreeModule
  (AsciiL asciiL_append asciiL_cons asciiL_lit leafText_ascii recvText_ascii)
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.RunSeg (sfixed snewline)

theorem name_ascii (c : Char) (hc : c.toNat < 128) (j : Nat) :
    AsciiL (c :: '_' :: (toString j).toList) := by
  have hds := decRun_toString j
  exact asciiL_cons hc (asciiL_cons (by decide)
    (fun d hd => Proofs.Wasm.Wax.Full.LexInt.ConstLex.digit_ascii (hds.2 d hd)))

theorem text_ascii {t : Silmaril.Wasm.IntType} : ∀ (c : KTree t) (p : Nat), AsciiL (c.text p)
  | .param k, p => by
    simp only [KTree.text]
    rw [Proofs.Wasm.Wax.Full.LexInt.Call.localName_toList']
    exact name_ascii 'x' (by decide) _
  | .lit b, p => leafText_ascii t p b
  | .call j a b, p => by
    have ha := text_ascii a Render.pAssign
    have hb := text_ascii b Render.pAssign
    have hf : AsciiL (Decompile.Convert.funcName j).toList := by
      rw [Proofs.Wasm.Wax.Full.LexInt.Call.funcName_toList]; exact name_ascii 'f' (by decide) j
    have hbody : AsciiL ((Decompile.Convert.funcName j).toList ++
        '(' :: (a.text Render.pAssign ++ ',' :: ' ' :: b.text Render.pAssign ++ [')'])) :=
      asciiL_append hf (asciiL_cons (by decide) (asciiL_append (asciiL_append ha
        (asciiL_cons (by decide) (asciiL_cons (by decide) hb))) (asciiL_lit (by decide))))
    show AsciiL (if Render.pPostfix < p then '(' :: (_ ++ [')']) else _)
    split
    · exact asciiL_cons (by decide) (asciiL_append hbody (asciiL_lit (by decide)))
    · exact hbody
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

/-- Production `lex` of the text, then `;` and a newline. -/
theorem lex_text {t : Silmaril.Wasm.IntType} (c : KTree t) (p : Nat) :
    ∃ ts, lex (String.ofList (c.text p ++ [';', '\n'])).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = ktreeKinds p c ++ [.semi, .eof] := by
  have ha : ascii (String.ofList (c.text p ++ [';', '\n'])).toList = true := by
    rw [String.toList_ofList]
    have h := asciiL_append (text_ascii c p) (asciiL_lit (l := [';', '\n']) (by decide))
    exact List.all_eq_true.mpr fun x hx => by simpa using h x hx
  obtain ⟨d, hdec, hX, -⟩ := Proofs.Wasm.Wax.Full.LexInt.StringLit.decode_ascii ha
  have hdsize : d.size = (c.text p).length + 2 := by
    have := congrArg List.length hX
    simp [String.toList_ofList] at this
    omega
  simp only [lex, hdec, bind, Except.bind]
  generalize (⟨d.map (·.1), d.map (·.2),
      (String.ofList (c.text p ++ [';', '\n'])).toUTF8.size⟩ :
    LexSource) = src at hX ⊢
  rw [String.toList_ofList] at hX
  obtain ⟨n1, s1⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.KTreeLex.seg_ktree c p (src := src)
    (pre := []) (post := ['\n']) (ch := ';') (by rw [hX]; simp)
    ⟨.inl (.inr (.inr (.inr rfl))), fun e => absurd e (by decide)⟩
  have hX' : src.chars.toList = c.text p ++ [';', '\n'] ++ [] := by rw [hX]; simp
  have s2 := sfixed hX' 0 1 (s := ";") (t := .semi) (c0 := ';') (rest := []) (c := '\n')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have s3 := snewline hX' 1 (by decide) (by decide)
  have s := RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp)
  have hsize : (c.text p).length + 1 + 1 = src.chars.size := by
    rw [← Array.length_toList, hX]; simp
  obtain ⟨ts, hrun, hts⟩ := RunSeg.finish s (by simpa using hsize) ((c.text p).length + 1 - n1)
  refine ⟨ts, ?_, by rw [hts]; simp⟩
  have hle := s1.1
  rw [hdsize]
  convert hrun using 2
  omega

/-- **Render, lex and parse one constant tree with direct calls.** -/
theorem readback {t : Silmaril.Wasm.IntType} (c : KTree t) (p : Nat) (hp : p ≤ Render.pPostfix)
    (n m : Nat) :
    ∃ s ts, Render.expr n p c.wax = .ok s ∧ lex (s ++ ";\n").toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = ktreeKinds p c ++ [.semi, .eof] ∧
      ∃ x k, (Parse.expr ts (m + 16 * c.ksize + 16) p false).run 0 =
          .ok ((x, k), (ktreeKinds p c).length) ∧
        relocInstr Loc.dummy x = c.wax ∧ (k = .plain ∨ k = .call) := by
  obtain ⟨ts, hlex, hts⟩ := lex_text c p
  refine ⟨String.ofList (c.text p), ts,
    Proofs.Wasm.Wax.Full.Decompile.Param.KTreeRender.render_ktree n c p, ?_, hts, ?_⟩
  · rw [show String.ofList (c.text p) ++ ";\n" = String.ofList (c.text p ++ [';', '\n']) by
      rw [String.ofList_append]]
    exact hlex
  · have hd : (KL ts).drop 0 = ktreeKinds p c ++ .semi :: [.eof] := by simp [KL, hts]
    obtain ⟨x, k, hx, hw, hk⟩ := KTreeParse.expr_ktreeKinds c m p .semi [.eof] 0
      (by simpa [Render.pPostfix] using hp) hd (Or.inl (by simp))
    exact ⟨x, k, by simpa [frun] using hx, hw, hk⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreeRead
