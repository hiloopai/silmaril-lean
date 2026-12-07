module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedModule.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSource.Thms
public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesWatLex
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesWatLayout
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxFunc
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesWatModule
import all Init.Data.String.Defs
import all Init.Data.Repr

@[expose] public section

/-! # Proofs: the production reader on the folded text

* The root node: `tnode_mem`, `flatAt_tnode` (the flat printer's `FlatAt` facts for the root's
  words), `first_word`.
* Pieces: `fp` (a tree's folded pieces), `fp_chars`, `fp_cons`.
* Well-formedness for `lexFull_pieces`: `node_wf`, `node_facts`, `fp_wf`.
* Tokens: `node_atoms` (from `flatAtoms_ktcode`), `fwordPieces_elemToks`, `fp_toks`.
* Functions and the document: `ffnPieces`, `allFoldedPieces`, `ffn_chars`,
  `folded_text_chars`, `ffnPieces_wf`, `allFoldedPieces_wf`, `ffn_toks`, `all_folded_toks`,
  `lex_folded`.
* Bracketing and the reader: `proper_ftree`, `proper_folded_fn`, `bracket_folded`,
  `sexpWatFullExec_folded`, `textCore_folded`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesFoldedText

open Silmaril Silmaril.Formats Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatLex
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param (KTreesWatModule.callsBelow_fs)

/-! ## The root node's instruction and words -/

theorem tnode_mem {t : Silmaril.Wasm.IntType} (c : KTree t) : c.tnode ∈ c.tcode := by
  cases c <;> simp [KTree.tnode, KTree.tcode]

theorem flatAt_tnode {t : Silmaril.Wasm.IntType} (n : Nat) (hn : n ≤ 10 ^ 20) (c : KTree t)
    (hc : c.callsBelow n = true) : FlatAt 1 c.tnode (kWords c.tnode) :=
  KTreesWatLayout.flatAt_ktcode n hn c hc c.tnode (tnode_mem c)

/-- The root's first word is the instruction mnemonic, which neither starts a comment nor an
annotation after `(`. -/
theorem first_word {t : Silmaril.Wasm.IntType} (c : KTree t) :
    ∃ w ws, kWords c.tnode = w :: ws ∧ (FPiece.word w).afterLp = true := by
  cases c with
  | param k => exact ⟨_, _, rfl, by decide⟩
  | lit b => cases t <;> exact ⟨_, _, rfl, by decide⟩
  | bin o a b =>
    refine ⟨_, _, rfl, ?_⟩
    show (FPiece.word (Wat.binOp (tnum t o))).afterLp = true
    rw [Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc.mnemonic_eq]
    cases t <;> cases o <;> (try cases ‹Silmaril.Wasm.Signedness›) <;> decide
  | call j a b => exact ⟨_, _, rfl, by decide⟩

/-! ## Pieces -/

/-- The pieces of a tree's folded text. -/
def fp {t : Silmaril.Wasm.IntType} : KTree t → List FPiece
  | .param k => [.lp] ++ fwordPieces (kWords (KTree.param (t := t) k).tnode) ++ [.rp]
  | .lit b => [.lp] ++ fwordPieces (kWords (KTree.lit (t := t) b).tnode) ++ [.rp]
  | .bin o a b =>
    [.lp] ++ fwordPieces (kWords (.binOp (tnum t o))) ++ [.sp] ++ fp a ++ [.sp] ++ fp b ++ [.rp]
  | .call j a b =>
    [.lp] ++ fwordPieces (kWords (tcall j)) ++ [.sp] ++ fp a ++ [.sp] ++ fp b ++ [.rp]

theorem fwp_chars (ws : List String) :
    (fwordPieces ws).flatMap FPiece.chars = (flatText ws).toList := fwordPieces_chars ws

theorem fp_chars {t : Silmaril.Wasm.IntType} : ∀ c : KTree t, fcharsOf (fp c) = c.foldedText.toList
  | .param k => by simp [fp, KTree.foldedText, fcharsOf, FPiece.chars, fwp_chars]
  | .lit b => by simp [fp, KTree.foldedText, fcharsOf, FPiece.chars, fwp_chars]
  | .bin o a b => by
    have ha := fp_chars a
    have hb := fp_chars b
    simp only [fcharsOf] at ha hb
    simp [fp, KTree.foldedText, fcharsOf, FPiece.chars, fwp_chars, ha, hb]
  | .call j a b => by
    have ha := fp_chars a
    have hb := fp_chars b
    simp only [fcharsOf] at ha hb
    simp [fp, KTree.foldedText, fcharsOf, FPiece.chars, fwp_chars, ha, hb]

theorem fp_cons {t : Silmaril.Wasm.IntType} (c : KTree t) : ∃ r, fp c = .lp :: r := by
  cases c <;> exact ⟨_, rfl⟩

/-! ## Well-formedness -/

theorem FWF_cons_ws {p : FPiece} (hp : fisWs p = true) {q : FPiece} {qs : List FPiece}
    (h : FWF (q :: qs) = true) : FWF (p :: q :: qs) = true := by
  simp only [FWF, Bool.and_eq_true]
  exact ⟨fpairOK_ws hp q, h⟩

/-- A node: `(` then the words, then the operands (each after a space), then `)`, then a tail
that starts with a piece that may follow a closing parenthesis. -/
theorem node_wf (ws : List String) (hne : ws ≠ []) (hw : ∀ w ∈ ws, fwordOK w = true)
    (hlp : ∀ w r, ws = w :: r → (FPiece.word w).afterLp = true)
    (K : List FPiece) (q : FPiece) (qs : List FPiece)
    (hK : FWF (K ++ .rp :: q :: qs) = true) (hKs : K = [] ∨ ∃ r, K = .sp :: r) :
    FWF ([.lp] ++ fwordPieces ws ++ K ++ .rp :: q :: qs) = true := by
  have hq : (K ++ .rp :: q :: qs).head?.map FPiece.follows = some true := by
    rcases hKs with rfl | ⟨r, rfl⟩ <;> rfl
  obtain ⟨q', qs', he⟩ : ∃ q' qs', K ++ .rp :: q :: qs = q' :: qs' := by
    cases K <;> exact ⟨_, _, rfl⟩
  rw [he] at hK hq
  have h1 := fwordPieces_wf ws hne hw q' qs' hK (by simpa using hq)
  obtain ⟨w, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hfw : ∃ rs, fwordPieces (w :: r) ++ q' :: qs' = .word w :: rs := by
    cases r <;> exact ⟨_, rfl⟩
  obtain ⟨rs, hrs⟩ := hfw
  rw [List.append_assoc, he, List.singleton_append, List.cons_append, hrs]
  rw [hrs] at h1
  simp only [FWF, fpairOK, Bool.and_eq_true]
  exact ⟨hlp w r rfl, h1⟩

theorem node_facts {t : Silmaril.Wasm.IntType} (n : Nat) (hn : n ≤ 10 ^ 20) (c : KTree t)
    (hc : c.callsBelow n = true) :
    kWords c.tnode ≠ [] ∧ (∀ w ∈ kWords c.tnode, fwordOK w = true) ∧
      ∀ w r, kWords c.tnode = w :: r → (FPiece.word w).afterLp = true := by
  have hflat := flatAt_tnode n hn c hc
  refine ⟨hflat.ne, fun w h => fwordOK_of_plain (hflat.words w h), ?_⟩
  intro w r h
  obtain ⟨w', r', h', hl⟩ := first_word c
  rw [h'] at h
  cases h
  exact hl

theorem fp_wf {t : Silmaril.Wasm.IntType} (n : Nat) (hn : n ≤ 10 ^ 20) :
    ∀ c : KTree t, c.callsBelow n = true → ∀ (q : FPiece) (qs : List FPiece),
      FWF (q :: qs) = true → q.follows = true → FWF (fp c ++ q :: qs) = true
  | .param k, hc, q, qs, hqs, _ => by
    obtain ⟨h1, h2, h3⟩ := node_facts n hn _ hc
    have hrq : FWF (FPiece.rp :: q :: qs) = true := by
      simp only [FWF, fpairOK, Bool.true_and]; exact hqs
    simpa [fp] using node_wf _ h1 h2 h3 [] q qs hrq (.inl rfl)
  | .lit b, hc, q, qs, hqs, _ => by
    obtain ⟨h1, h2, h3⟩ := node_facts n hn _ hc
    have hrq : FWF (FPiece.rp :: q :: qs) = true := by
      simp only [FWF, fpairOK, Bool.true_and]; exact hqs
    simpa [fp] using node_wf _ h1 h2 h3 [] q qs hrq (.inl rfl)
  | .bin o a b, hc, q, qs, hqs, _ => by
    obtain ⟨h1, h2, h3⟩ := node_facts n hn _ hc
    simp only [KTree.callsBelow, Bool.and_eq_true] at hc
    have hrq : FWF (FPiece.rp :: q :: qs) = true := by
      simp only [FWF, fpairOK, Bool.true_and]; exact hqs
    have hb := fp_wf n hn b hc.2 .rp (q :: qs) hrq rfl
    obtain ⟨rb, hrb⟩ := fp_cons b
    have hb' : FWF (FPiece.sp :: (fp b ++ .rp :: q :: qs)) = true := by
      rw [hrb] at hb ⊢; exact FWF_cons_ws rfl hb
    have ha := fp_wf n hn a hc.1 .sp _ hb' rfl
    obtain ⟨ra, hra⟩ := fp_cons a
    have ha' : FWF (FPiece.sp :: (fp a ++ .sp :: (fp b ++ .rp :: q :: qs))) = true := by
      rw [hra] at ha ⊢; exact FWF_cons_ws rfl ha
    have := node_wf _ h1 h2 h3 ([.sp] ++ fp a ++ [.sp] ++ fp b) q qs
      (by simpa using ha') (.inr ⟨_, rfl⟩)
    simpa [fp, KTree.tnode] using this
  | .call j a b, hc, q, qs, hqs, _ => by
    obtain ⟨h1, h2, h3⟩ := node_facts n hn _ hc
    simp only [KTree.callsBelow, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hrq : FWF (FPiece.rp :: q :: qs) = true := by
      simp only [FWF, fpairOK, Bool.true_and]; exact hqs
    have hb := fp_wf n hn b hc.2 .rp (q :: qs) hrq rfl
    obtain ⟨rb, hrb⟩ := fp_cons b
    have hb' : FWF (FPiece.sp :: (fp b ++ .rp :: q :: qs)) = true := by
      rw [hrb] at hb ⊢; exact FWF_cons_ws rfl hb
    have ha := fp_wf n hn a hc.1.2 .sp _ hb' rfl
    obtain ⟨ra, hra⟩ := fp_cons a
    have ha' : FWF (FPiece.sp :: (fp a ++ .sp :: (fp b ++ .rp :: q :: qs))) = true := by
      rw [hra] at ha ⊢; exact FWF_cons_ws rfl ha
    have := node_wf _ h1 h2 h3 ([.sp] ++ fp a ++ [.sp] ++ fp b) q qs
      (by simpa using ha') (.inr ⟨_, rfl⟩)
    simpa [fp, KTree.tnode] using this

/-! ## Tokens -/

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex (toks_listOf elemToks_append)

/-- The atoms of a node's words. -/
abbrev wordAtoms (ws : List String) : List SExp := ws.map fun w => .atom (classify w.toList)

theorem flatAtoms_one (i : Target.TInstr) : flatAtoms kWords [i] = wordAtoms (kWords i) := by
  simp [flatAtoms]

/-- The root's word atoms are the folded node's head and immediates. -/
theorem node_atoms {t : Silmaril.Wasm.IntType} :
    ∀ c : KTree t, wordAtoms (kWords c.tnode) =
      match c.ftree with | .node name imms _ _ => .atom (.sym name) :: imms
  | .param k => by
    have h := flatAtoms_ktcode (KTree.param (t := t) k)
    rw [show (KTree.param (t := t) k).tcode = [(KTree.param (t := t) k).tnode] from rfl,
      flatAtoms_one] at h
    rw [h]; rfl
  | .lit b => by
    have h := flatAtoms_ktcode (KTree.lit (t := t) b)
    rw [show (KTree.lit (t := t) b).tcode = [(KTree.lit (t := t) b).tnode] from rfl,
      flatAtoms_one] at h
    rw [h]; rfl
  | .bin o a b => by
    have h := flatAtoms_ktcode (KTree.bin o a b)
    have ha := flatAtoms_ktcode a
    have hb := flatAtoms_ktcode b
    simp only [KTree.tcode, flatAtoms, List.flatMap_append] at h ha hb
    rw [ha, hb] at h
    simp only [KTree.srcToks, List.append_assoc] at h
    have h' := List.append_cancel_left (List.append_cancel_left h)
    simpa [KTree.tnode, KTree.ftree] using h'
  | .call j a b => by
    have h := flatAtoms_ktcode (KTree.call j a b)
    have ha := flatAtoms_ktcode a
    have hb := flatAtoms_ktcode b
    simp only [KTree.tcode, flatAtoms, List.flatMap_append] at h ha hb
    rw [ha, hb] at h
    simp only [KTree.srcToks, List.append_assoc] at h
    have h' := List.append_cancel_left (List.append_cancel_left h)
    simpa [KTree.tnode, KTree.ftree] using h'

theorem fwordPieces_elemToks (ws : List String) :
    ftoksOf (fwordPieces ws) = elemToks (wordAtoms ws) := by
  rw [fwordPieces_toks, elemToks]
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.flatten_cons, ih]
    rfl

theorem fp_toks {t : Silmaril.Wasm.IntType} : ∀ c : KTree t, ftoksOf (fp c) = toks c.ftree.sexp
  | .param k => by
    have h := node_atoms (KTree.param (t := t) k)
    simp only [fp, ftoksOf_append, fwordPieces_elemToks, h]
    rw [show (KTree.param (t := t) k).ftree.sexp = listOf [.atom (.sym "local.get"),
      .atom (.id (Convert.localName k.val))] from rfl, toks_listOf]
    simp [KTree.ftree, ftoksOf, FPiece.toks]
  | .lit b => by
    have h := node_atoms (KTree.lit (t := t) b)
    simp only [fp, ftoksOf_append, fwordPieces_elemToks, h]
    rw [show (KTree.lit (t := t) b).ftree.sexp = listOf [.atom (.sym (constKw t)),
      .atom (.sym (Literal.intSpelling b))] from rfl, toks_listOf]
    simp [KTree.ftree, ftoksOf, FPiece.toks]
  | .bin o a b => by
    have h := node_atoms (KTree.bin o a b)
    simp only [KTree.tnode] at h
    simp only [fp, ftoksOf_append, fwordPieces_elemToks, h, fp_toks a, fp_toks b]
    rw [show (KTree.bin o a b).ftree.sexp = listOf [.atom (.sym (opKeyword t o)), a.ftree.sexp,
      b.ftree.sexp] from rfl, toks_listOf]
    simp [KTree.ftree, ftoksOf, FPiece.toks, elemToks]
  | .call j a b => by
    have h := node_atoms (KTree.call j a b)
    simp only [KTree.tnode] at h
    simp only [fp, ftoksOf_append, fwordPieces_elemToks, h, fp_toks a, fp_toks b]
    rw [show (KTree.call j a b).ftree.sexp = listOf [.atom (.sym "call"),
      .atom (.id (Convert.funcName j)), a.ftree.sexp, b.ftree.sexp] from rfl, toks_listOf]
    simp [KTree.ftree, ftoksOf, FPiece.toks, elemToks]

/-! ## Functions and the document -/

/-- A folded function's pieces: the flat head lines, the body line, `)`. -/
def ffnPieces (i : Nat) (f : KFn) (name : String) : List FPiece :=
  headPieces i f name ++ [.sp, .sp] ++ fp f.2 ++ [.nl, .rp, .nl]

/-- All pieces of the folded text. -/
def allFoldedPieces (fs : List (String × KFn)) : List FPiece :=
  typePieces .i32 ++ typePieces .i64 ++ fs.zipIdx.flatMap fun (p, i) => ffnPieces i p.2 p.1

theorem ffn_chars (i : Nat) (f : KFn) (name : String) :
    ((kFnFoldedLines i f name).flatMap fun l => (l.render ++ "\n").toList) =
      fcharsOf (ffnPieces i f name) := by
  unfold kFnFoldedLines
  rw [head_eq, List.flatMap_append, headLines_chars]
  simp only [ffnPieces, fcharsOf_append, fp_chars]
  simp [fcharsOf, FPiece.chars, Wat.Line.render]

theorem ffns_chars : ∀ L : List ((String × KFn) × Nat),
    ((L.flatMap fun x => kFnFoldedLines x.2 x.1.2 x.1.1).flatMap
      fun (l : Wat.Line) => (l.render ++ "\n").toList) =
    L.flatMap fun x => fcharsOf (ffnPieces x.2 x.1.2 x.1.1)
  | [] => rfl
  | x :: L => by
    rw [List.flatMap_cons, List.flatMap_append, ffn_chars, ffns_chars L, List.flatMap_cons]

theorem folded_text_chars (fs : List (String × KFn)) :
    (ktreesFoldedWatText fs).toList = fcharsOf (allFoldedPieces fs) := by
  rw [ktreesFoldedWatText, toList_join_map, ktreesFoldedWatLines, List.flatMap_append,
    List.flatMap_append, type_chars, type_chars]
  have h := ffns_chars fs.zipIdx
  simp only [allFoldedPieces, fcharsOf_append, fcharsOf_flatMap]
  exact congrArg _ h

theorem ffnPieces_wf (n : Nat) (hn : n ≤ 10 ^ 20) (i : Nat) (f : KFn) (name : String)
    (hi : PlainWord (Escape.idSpelling (Convert.funcName i))) (hnm : name.toUTF8.size < 2 ^ 32)
    (hc : f.2.callsBelow n = true) : FWF (ffnPieces i f name) = true := by
  unfold ffnPieces
  rw [List.append_assoc, List.append_assoc]
  refine FWF_append _ _ (headPieces_wf i f name hi hnm) ?_ (by simp [headPieces])
  have hb := fp_wf n hn f.2 hc .nl [.rp, .nl] rfl rfl
  obtain ⟨r, hr⟩ := fp_cons f.2
  rw [hr] at hb
  rw [hr]
  exact FWF_cons_ws rfl (FWF_cons_ws rfl hb)

theorem allFoldedPieces_wf (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hcalls : callsOk fs = true) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    FWF (allFoldedPieces fs) = true := by
  have h20 : (2 : Nat) ^ 32 ≤ 10 ^ 20 := by decide
  unfold allFoldedPieces
  refine FWF_append _ _ (FWF_append _ _ (typePieces_wf _) (typePieces_wf _) (by simp [typePieces]))
    ?_ (by simp [typePieces])
  refine FWF_flatMap _ _ fun x hx => ⟨?_, by simp [ffnPieces, headPieces]⟩
  obtain ⟨⟨p, i⟩, rfl⟩ : ∃ y, x = y := ⟨x, rfl⟩
  have hp : p ∈ fs := List.fst_mem_of_mem_zipIdx hx
  have hi : i < fs.length := by
    have := List.mem_zipIdx' hx
    omega
  have hw := KTreesWatLayout.call_word i (by omega)
  exact ffnPieces_wf fs.length (by omega) i p.2 p.1 hw.1 (hn p hp)
    (KTreesWatModule.callsBelow_fs fs hcalls p hp)

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex (brackets brackets_elems)

theorem ffn_toks (i : Nat) (f : KFn) (name : String) :
    ftoksOf (ffnPieces i f name) = toks (kFnFoldedTree i f name) := by
  rw [kFnFoldedTree, toks_listOf, elemToks_append, ffnPieces, ftoksOf_append, ftoksOf_append,
    ftoksOf_append, head_toks, fp_toks]
  simp [ftoksOf, FPiece.toks, elemToks]

/-- The folded document's trees. -/
def kFoldedTrees (fs : List (String × KFn)) : List SExp :=
  kTypeTree .i32 :: kTypeTree .i64 :: fs.zipIdx.map fun (p, i) => kFnFoldedTree i p.2 p.1

theorem all_folded_toks (fs : List (String × KFn)) :
    ftoksOf (allFoldedPieces fs) = elemToks (kFoldedTrees fs) := by
  simp only [allFoldedPieces, kFoldedTrees, ftoksOf_append, type_toks, elemToks, List.map_cons,
    List.flatten_cons, List.append_assoc, List.map_map]
  congr 2
  simp only [ftoksOf, List.flatMap_assoc]
  rw [List.flatten_eq_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  rintro ⟨p, i⟩ -
  have := ffn_toks i p.2 p.1
  simpa [ftoksOf] using this

theorem lex_folded (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hcalls : callsOk fs = true) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    lexGoFull .core3 ((ktreesFoldedWatText fs).toList.length + 1) (ktreesFoldedWatText fs).toList =
      some (elemToks (kFoldedTrees fs)) := by
  have hnil : ∀ m ≥ 1, lexGoFull .core3 m [] = some [] := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have h := lexFull_pieces (allFoldedPieces fs) (allFoldedPieces_wf fs hlen hcalls hn) [] [] 1 hnil
  rw [folded_text_chars]
  have := h ((fcharsOf (allFoldedPieces fs)).length + 1) (by omega)
  simpa [all_folded_toks] using this

/-! ## Bracketing and the reader -/

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param (OpTreeWaxLex.Proper)

theorem proper_ftree {t : Silmaril.Wasm.IntType} : ∀ c : KTree t, OpTreeWaxLex.Proper c.ftree.sexp
  | .param k => by
    show OpTreeWaxLex.Proper
      (listOf [.atom (.sym "local.get"), .atom (.id (Convert.localName k.val))])
    refine .list ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) <;> exact .atom _
  | .lit b => by
    show OpTreeWaxLex.Proper
      (listOf [.atom (.sym (constKw t)), .atom (.sym (Literal.intSpelling b))])
    refine .list ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) <;> exact .atom _
  | .bin o a b => by
    show OpTreeWaxLex.Proper (listOf [.atom (.sym (opKeyword t o)), a.ftree.sexp, b.ftree.sexp])
    refine .list ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl)
    · exact .atom _
    · exact proper_ftree a
    · exact proper_ftree b
  | .call j a b => by
    show OpTreeWaxLex.Proper (listOf [.atom (.sym "call"), .atom (.id (Convert.funcName j)),
      a.ftree.sexp, b.ftree.sexp])
    refine .list ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl)
    · exact .atom _
    · exact .atom _
    · exact proper_ftree a
    · exact proper_ftree b

theorem proper_folded_fn (i : Nat) (f : KFn) (name : String) :
    OpTreeWaxLex.Proper (kFnFoldedTree i f name) := by
  refine .list ?_
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · simp only [kFnHead, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .atom _
    · exact .atom _
    all_goals
      refine .list ?_
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> exact .atom _
  · simp only [List.mem_singleton] at hx
    subst hx
    exact proper_ftree f.2

theorem bracket_folded (fs : List (String × KFn)) :
    bracketExec? (elemToks (kFoldedTrees fs)) = some (doc (kFoldedTrees fs)) := by
  have hp : ∀ x ∈ kFoldedTrees fs, OpTreeWaxLex.Proper x := by
    intro x hx
    simp only [kFoldedTrees, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨⟨p, i⟩, -, rfl⟩
    · exact proper_type _
    · exact proper_type _
    · exact proper_folded_fn i p.2 p.1
  have hgo : ∀ m ≥ 1, treesGo m [] = some ([], []) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have := brackets_elems _ (fun x hx => brackets (hp x hx)) [] [] [] 1 hgo
    ((elemToks (kFoldedTrees fs)).length + 1) (by omega)
  simp only [List.append_nil] at this
  simp only [bracketExec?, treesExec?, this]
  rfl

/-- **The production reader on the folded text.** -/
theorem sexpWatFullExec_folded (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hcalls : callsOk fs = true) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    sexpWatFullExec? .core3 (ktreesFoldedWatText fs) = some (ktreesFoldedDoc fs) := by
  have hl := lex_folded fs hlen hcalls hn
  have hb := bracket_folded fs
  have hfull : sexpWat .core3 (ktreesFoldedWatText fs) (doc (kFoldedTrees fs)) :=
    ⟨_, lexGoFull_sound .core3 _ _ _ hl, bracketExec?_sound hb⟩
  show _ = some (doc (kFoldedTrees fs))
  unfold sexpWatFullExec?
  cases hbyte : sexpWatByteExec? .core3 (ktreesFoldedWatText fs) with
  | some tree =>
    have h1 := sexpWat_of_byteExec hbyte
    have := sexpWat_functional .core3 h1 hfull
    simp only [this]
  | none =>
    simp only [hl, Option.bind_some, hb]

/-- **`textCore` on the folded text**: the reader, then `parseSupported?`. -/
theorem textCore_folded (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hcalls : callsOk fs = true) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    CoreWat.textCore (ktreesFoldedWatText fs) = some (ktreesMod fs) := by
  rw [CoreWat.textCore, sexpWatFullExec_folded fs hlen hcalls hn, Option.bind_some]
  exact parseSupported_ktreesFoldedDoc_of_callsOk fs hlen hcalls

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesFoldedText
