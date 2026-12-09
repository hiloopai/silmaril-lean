module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PreLayout.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FlatLineLex.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxText.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxText.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxLex

@[expose] public section

/-! # Proofs: the native module layout around an open body -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncText

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Target
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex

theorem renderModule_oneFunc (t : Silmaril.Wasm.IntType) {body : List TInstr}
    (h : BodyFixed body) (hne : body ≠ []) :
    Wat.renderModule .plain (oneFuncLowered t body) =
      (Wat.renderInstrs body 1).map (oneFuncText t) := by
  have hb : body.isEmpty = false := by simpa using hne
  unfold Wat.renderModule
  simp only [noIf_oneFunc t h, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    expandChecked_oneFunc t h, declareRefs_oneFunc t h, aliases_oneFunc t h, bind, Except.bind,
    pure, Except.pure]
  unfold Wat.renderInstrs
  cases hl : Wat.instrsLines 1 body with
  | error e =>
    simp [oneFuncLowered, typesField, Wat.fieldLines, hb, hl, bind, Except.bind, pure,
      Except.pure, List.mapM_cons, Except.map]
  | ok ls =>
    simp [oneFuncLowered, typesField, Wat.fieldLines, hb, hl, bind, Except.bind, pure,
      Except.pure, List.mapM_cons, List.mapM_nil, Except.map, oneFuncText, headerText,
      waxHeader, treeTypes, treeTypeUse, funcTypeUse, String.append_assoc]
    rfl

/-! ## Both families, through the common header -/

theorem tcode_ne (t : Silmaril.Wasm.IntType) (e : OpTree) : e.tcode t ≠ [] := by
  cases e <;> simp [OpTree.tcode]

theorem ctcode_ne {t : Silmaril.Wasm.IntType} (c : CTree t) : c.tcode ≠ [] := by
  cases c <;> simp [CTree.tcode]

theorem renderModule_treeLowered_flat (t : Silmaril.Wasm.IntType) (e : OpTree) :
    Wat.renderModule .plain (treeLowered t e) = .ok (oneFuncText t (flatBodyText (e.tcode t))) := by
  rw [treeLowered_eq_oneFunc, renderModule_oneFunc t (bodyFixed_tcode t e) (tcode_ne t e),
    renderInstrs_flat 1 straightWords _ (flatAt_optree 1 (by omega) t e)]
  rfl

theorem renderModule_ctreeLowered_flat (t : Silmaril.Wasm.IntType) (c : CTree t) :
    Wat.renderModule .plain (ctreeLowered t c) = .ok (oneFuncText t (flatBodyText c.tcode)) := by
  rw [ctreeLowered_eq_oneFunc, renderModule_oneFunc t (bodyFixed_ctcode c) (ctcode_ne c),
    renderInstrs_flat 1 straightWords _ (flatAt_ctree 1 (by omega) c)]
  rfl

theorem waxText_eq (t : Silmaril.Wasm.IntType) (e : OpTree) :
    waxText t e = oneFuncText t (flatBodyText (e.tcode t)) := by
  have h := (renderModule_treeLowered_eq t e).symm.trans (renderModule_treeLowered_flat t e)
  injection h

theorem ctreeWaxText_eq (t : Silmaril.Wasm.IntType) (c : CTree t) :
    ctreeWaxText t c = oneFuncText t (flatBodyText c.tcode) := by
  have h := (renderModule_ctreeLowered_eq t c).symm.trans (renderModule_ctreeLowered_flat t c)
  injection h

/-! ## Lexing the module text, with the header obligation explicit -/

theorem lex_close : ∀ m ≥ 3, lexGo .core3 m [')', '\n'] = some [.rp] := by
  have hnil : ∀ m ≥ 1, lexGo .core3 m [] = some [] := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  intro m hm
  have := lex_pieces [.rp, .nl] (by decide) [] [] 1 hnil m (by simp [charsOf, Piece.chars]; omega)
  simpa [charsOf, toksOf, Piece.chars, Piece.toks] using this

theorem lex_oneFuncText_of (t : Silmaril.Wasm.IntType) (words : TInstr → List String)
    (is : List TInstr) (h : ∀ i ∈ is, FlatAt 1 i (words i)) {s : String}
    (hs : Wat.renderInstrs is 1 = .ok s) (H : List Tok) (M : Nat)
    (hH : ∀ (R : Chars) (ts : List Tok) (N : Nat), (∀ m ≥ N, lexGo .core3 m R = some ts) →
      ∀ m ≥ N + M, lexGo .core3 m ((headerText t).toList ++ R) = some (H ++ ts)) :
    ∀ m ≥ 3 + s.length + M, lexGo .core3 m (oneFuncText t s).toList =
      some (H ++ (elemToks (flatAtoms words is) ++ [.rp])) := by
  intro m hm
  have hb := lex_renderInstrs_flat 1 words is h hs [')', '\n'] [.rp] 3 lex_close
  have := hH _ _ (3 + s.length) hb m hm
  simpa [oneFuncText, String.toList_append, List.append_assoc] using this

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncText
