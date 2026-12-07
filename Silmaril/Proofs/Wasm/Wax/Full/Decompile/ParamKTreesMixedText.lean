module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixedText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixedModule.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesFoldedText
import all Init.Data.String.Defs
import all Init.Data.Repr

@[expose] public section

/-! # Proofs: the production reader on the mixed text

* Pieces: `mp` (a plan's body pieces: `fp` for folded items, flat word pieces for flat nodes),
  `mp_chars`, `mp_cons`, `fwordPieces_cons`.
* Well-formedness and tokens: `mp_wf`, `mp_toks` (from `node_atoms` and `fp_toks`).
* Functions and the document: `mfnPieces`, `allMixedPieces`, `mfn_chars`, `mixed_text_chars`,
  `mfnPieces_wf`, `allMixedPieces_wf`, `mfn_toks`, `all_mixed_toks`, `lex_mixed`.
* Bracketing and the reader: `proper_toks`, `proper_mixed_fn`, `bracket_mixed`,
  `sexpWatFullExec_mixed`, `textCore_mixed`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesMixedText

open Silmaril Silmaril.Formats Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatLex
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesFoldedText
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param (KTreesWatModule.callsBelow_fs)

/-- The pieces of a plan's body text. -/
def mp {t : Silmaril.Wasm.IntType} : {c : KTree t} → KMix c → List FPiece
  | _, .fold c => fp c
  | _, .param k => fwordPieces (kWords (KTree.param (t := t) k).tnode)
  | _, .lit b => fwordPieces (kWords (KTree.lit (t := t) b).tnode)
  | _, .bin o ma mb =>
    mp ma ++ [.sp] ++ mp mb ++ [.sp] ++ fwordPieces (kWords (.binOp (tnum t o)))
  | _, .call j ma mb => mp ma ++ [.sp] ++ mp mb ++ [.sp] ++ fwordPieces (kWords (tcall j))

theorem mp_chars {t : Silmaril.Wasm.IntType} : ∀ {c : KTree t} (m : KMix c),
    fcharsOf (mp m) = m.text.toList
  | _, .fold c => fp_chars c
  | _, .param _ => by simp [mp, KMix.text, fcharsOf, fwp_chars]
  | _, .lit _ => by simp [mp, KMix.text, fcharsOf, fwp_chars]
  | _, .bin o ma mb => by
    have ha := mp_chars ma
    have hb := mp_chars mb
    simp only [fcharsOf] at ha hb
    simp [mp, KMix.text, fcharsOf, FPiece.chars, fwp_chars, ha, hb]
  | _, .call j ma mb => by
    have ha := mp_chars ma
    have hb := mp_chars mb
    simp only [fcharsOf] at ha hb
    simp [mp, KMix.text, fcharsOf, FPiece.chars, fwp_chars, ha, hb]

theorem fwordPieces_cons (ws : List String) (h : ws ≠ []) : ∃ x r, fwordPieces ws = x :: r := by
  obtain ⟨w, r, rfl⟩ := List.exists_cons_of_ne_nil h
  cases r <;> exact ⟨_, _, rfl⟩

theorem mp_cons {t : Silmaril.Wasm.IntType} (n : Nat) (hn : n ≤ 10 ^ 20) :
    ∀ {c : KTree t} (m : KMix c), c.callsBelow n = true → ∃ x r, mp m = x :: r
  | _, .fold c, _ => by obtain ⟨r, h⟩ := fp_cons c; exact ⟨_, _, h⟩
  | _, .param k, hc => fwordPieces_cons _ (node_facts n hn _ hc).1
  | _, .lit b, hc => fwordPieces_cons _ (node_facts n hn _ hc).1
  | _, .bin o ma mb, hc => by
    simp only [KTree.callsBelow, Bool.and_eq_true] at hc
    obtain ⟨x, r, h⟩ := mp_cons n hn ma hc.1
    exact ⟨x, r ++ .sp :: (mp mb ++ .sp :: fwordPieces (kWords (.binOp (tnum t o)))),
      by simp [mp, h]⟩
  | _, .call j ma mb, hc => by
    simp only [KTree.callsBelow, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨x, r, h⟩ := mp_cons n hn ma hc.1.2
    exact ⟨x, r ++ .sp :: (mp mb ++ .sp :: fwordPieces (kWords (tcall j))), by simp [mp, h]⟩

theorem mp_wf {t : Silmaril.Wasm.IntType} (n : Nat) (hn : n ≤ 10 ^ 20) :
    ∀ {c : KTree t} (m : KMix c), c.callsBelow n = true → ∀ (q : FPiece) (qs : List FPiece),
      FWF (q :: qs) = true → q.follows = true → FWF (mp m ++ q :: qs) = true
  | _, .fold c, hc, q, qs, hqs, hf => fp_wf n hn c hc q qs hqs hf
  | _, .param k, hc, q, qs, hqs, hf => by
    obtain ⟨h1, h2, -⟩ := node_facts n hn _ hc
    exact fwordPieces_wf _ h1 h2 q qs hqs hf
  | _, .lit b, hc, q, qs, hqs, hf => by
    obtain ⟨h1, h2, -⟩ := node_facts n hn _ hc
    exact fwordPieces_wf _ h1 h2 q qs hqs hf
  | _, .bin o ma mb, hc, q, qs, hqs, hf => by
    obtain ⟨h1, h2, -⟩ := node_facts n hn _ hc
    simp only [KTree.callsBelow, Bool.and_eq_true] at hc
    simp only [KTree.tnode] at h1 h2
    have hw := fwordPieces_wf _ h1 h2 q qs hqs hf
    obtain ⟨x, r, hxr⟩ := fwordPieces_cons _ h1
    have hw' : FWF (.sp :: (fwordPieces (kWords (.binOp (tnum t o))) ++ q :: qs)) = true := by
      rw [hxr, List.cons_append] at hw ⊢; exact FWF_cons_ws rfl hw
    have hb := mp_wf n hn mb hc.2 .sp _ hw' rfl
    obtain ⟨y, s, hys⟩ := mp_cons n hn mb hc.2
    have hb' : FWF (.sp :: (mp mb ++ .sp ::
        (fwordPieces (kWords (.binOp (tnum t o))) ++ q :: qs))) = true := by
      rw [hys, List.cons_append] at hb ⊢; exact FWF_cons_ws rfl hb
    have ha := mp_wf n hn ma hc.1 .sp _ hb' rfl
    simpa [mp] using ha
  | _, .call j ma mb, hc, q, qs, hqs, hf => by
    obtain ⟨h1, h2, -⟩ := node_facts n hn _ hc
    simp only [KTree.callsBelow, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [KTree.tnode] at h1 h2
    have hw := fwordPieces_wf _ h1 h2 q qs hqs hf
    obtain ⟨x, r, hxr⟩ := fwordPieces_cons _ h1
    have hw' : FWF (.sp :: (fwordPieces (kWords (tcall j)) ++ q :: qs)) = true := by
      rw [hxr, List.cons_append] at hw ⊢; exact FWF_cons_ws rfl hw
    have hb := mp_wf n hn mb hc.2 .sp _ hw' rfl
    obtain ⟨y, s, hys⟩ := mp_cons n hn mb hc.2
    have hb' : FWF (.sp :: (mp mb ++ .sp :: (fwordPieces (kWords (tcall j)) ++ q :: qs))) =
        true := by
      rw [hys, List.cons_append] at hb ⊢; exact FWF_cons_ws rfl hb
    have ha := mp_wf n hn ma hc.1.2 .sp _ hb' rfl
    simpa [mp] using ha

/-! ## Tokens -/

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex (toks_listOf elemToks_append)

theorem mp_toks {t : Silmaril.Wasm.IntType} : ∀ {c : KTree t} (m : KMix c),
    ftoksOf (mp m) = elemToks m.toks
  | _, .fold c => by
    rw [mp, fp_toks, KMix.toks]
    simp [elemToks]
  | _, .param k => by
    have h := node_atoms (KTree.param (t := t) k)
    rw [mp, fwordPieces_elemToks, h]
    rfl
  | _, .lit b => by
    have h := node_atoms (KTree.lit (t := t) b)
    rw [mp, fwordPieces_elemToks, h]
    rfl
  | _, @KMix.bin _ o a b ma mb => by
    have h := node_atoms (KTree.bin o a b)
    simp only [KTree.tnode] at h
    simp only [mp, ftoksOf_append, fwordPieces_elemToks, h, mp_toks ma, mp_toks mb, KMix.toks,
      elemToks_append]
    simp [ftoksOf, FPiece.toks, KTree.ftree]
  | _, @KMix.call _ j a b ma mb => by
    have h := node_atoms (KTree.call j a b)
    simp only [KTree.tnode] at h
    simp only [mp, ftoksOf_append, fwordPieces_elemToks, h, mp_toks ma, mp_toks mb, KMix.toks,
      elemToks_append]
    simp [ftoksOf, FPiece.toks, KTree.ftree]

/-! ## Functions and the document -/

/-- A mixed function's pieces: the flat head lines, the body line, `)`. -/
def mfnPieces (P : (f : KFn) → KMix f.2) (i : Nat) (f : KFn) (name : String) : List FPiece :=
  headPieces i f name ++ [.sp, .sp] ++ mp (P f) ++ [.nl, .rp, .nl]

/-- All pieces of the mixed text. -/
def allMixedPieces (P : (f : KFn) → KMix f.2) (fs : List (String × KFn)) : List FPiece :=
  typePieces .i32 ++ typePieces .i64 ++ fs.zipIdx.flatMap fun (p, i) => mfnPieces P i p.2 p.1

theorem mfn_chars (P : (f : KFn) → KMix f.2) (i : Nat) (f : KFn) (name : String) :
    ((kFnMixedLines P i f name).flatMap fun l => (l.render ++ "\n").toList) =
      fcharsOf (mfnPieces P i f name) := by
  unfold kFnMixedLines
  rw [head_eq, List.flatMap_append, headLines_chars]
  simp only [mfnPieces, fcharsOf_append, mp_chars]
  simp [fcharsOf, FPiece.chars, Wat.Line.render]

theorem mfns_chars (P : (f : KFn) → KMix f.2) : ∀ L : List ((String × KFn) × Nat),
    ((L.flatMap fun x => kFnMixedLines P x.2 x.1.2 x.1.1).flatMap
      fun (l : Wat.Line) => (l.render ++ "\n").toList) =
    L.flatMap fun x => fcharsOf (mfnPieces P x.2 x.1.2 x.1.1)
  | [] => rfl
  | x :: L => by
    rw [List.flatMap_cons, List.flatMap_append, mfn_chars, mfns_chars P L, List.flatMap_cons]

theorem mixed_text_chars (P : (f : KFn) → KMix f.2) (fs : List (String × KFn)) :
    (ktreesMixedWatText P fs).toList = fcharsOf (allMixedPieces P fs) := by
  rw [ktreesMixedWatText, toList_join_map, ktreesMixedWatLines, List.flatMap_append,
    List.flatMap_append, type_chars, type_chars]
  have h := mfns_chars P fs.zipIdx
  simp only [allMixedPieces, fcharsOf_append, fcharsOf_flatMap]
  exact congrArg _ h

theorem mfnPieces_wf (P : (f : KFn) → KMix f.2) (n : Nat) (hn : n ≤ 10 ^ 20) (i : Nat)
    (f : KFn) (name : String) (hi : PlainWord (Escape.idSpelling (Convert.funcName i)))
    (hnm : name.toUTF8.size < 2 ^ 32) (hc : f.2.callsBelow n = true) :
    FWF (mfnPieces P i f name) = true := by
  unfold mfnPieces
  rw [List.append_assoc, List.append_assoc]
  refine FWF_append _ _ (headPieces_wf i f name hi hnm) ?_ (by simp [headPieces])
  have hb := mp_wf n hn (P f) hc .nl [.rp, .nl] rfl rfl
  obtain ⟨x, r, hr⟩ := mp_cons n hn (P f) hc
  rw [hr, List.cons_append] at hb
  rw [hr, List.cons_append]
  exact FWF_cons_ws rfl (FWF_cons_ws rfl hb)

theorem allMixedPieces_wf (P : (f : KFn) → KMix f.2) (fs : List (String × KFn))
    (hlen : fs.length < 2 ^ 32) (hcalls : callsOk fs = true)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) : FWF (allMixedPieces P fs) = true := by
  have h20 : (2 : Nat) ^ 32 ≤ 10 ^ 20 := by decide
  unfold allMixedPieces
  refine FWF_append _ _ (FWF_append _ _ (typePieces_wf _) (typePieces_wf _) (by simp [typePieces]))
    ?_ (by simp [typePieces])
  refine FWF_flatMap _ _ fun x hx => ⟨?_, by simp [mfnPieces, headPieces]⟩
  obtain ⟨⟨p, i⟩, rfl⟩ : ∃ y, x = y := ⟨x, rfl⟩
  have hp : p ∈ fs := List.fst_mem_of_mem_zipIdx hx
  have hi : i < fs.length := by
    have := List.mem_zipIdx' hx
    omega
  have hw := KTreesWatLayout.call_word i (by omega)
  exact mfnPieces_wf P fs.length (by omega) i p.2 p.1 hw.1 (hn p hp)
    (KTreesWatModule.callsBelow_fs fs hcalls p hp)

theorem mfn_toks (P : (f : KFn) → KMix f.2) (i : Nat) (f : KFn) (name : String) :
    ftoksOf (mfnPieces P i f name) = toks (kFnMixedTree P i f name) := by
  rw [kFnMixedTree, toks_listOf, elemToks_append, mfnPieces, ftoksOf_append, ftoksOf_append,
    ftoksOf_append, head_toks, mp_toks]
  simp [ftoksOf, FPiece.toks]

/-- The mixed document's trees. -/
def kMixedTrees (P : (f : KFn) → KMix f.2) (fs : List (String × KFn)) : List SExp :=
  kTypeTree .i32 :: kTypeTree .i64 :: fs.zipIdx.map fun (p, i) => kFnMixedTree P i p.2 p.1

theorem all_mixed_toks (P : (f : KFn) → KMix f.2) (fs : List (String × KFn)) :
    ftoksOf (allMixedPieces P fs) = elemToks (kMixedTrees P fs) := by
  simp only [allMixedPieces, kMixedTrees, ftoksOf_append, type_toks, elemToks, List.map_cons,
    List.flatten_cons, List.append_assoc, List.map_map]
  congr 2
  simp only [ftoksOf, List.flatMap_assoc]
  rw [List.flatten_eq_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  rintro ⟨p, i⟩ -
  have := mfn_toks P i p.2 p.1
  simpa [ftoksOf] using this

theorem lex_mixed (P : (f : KFn) → KMix f.2) (fs : List (String × KFn))
    (hlen : fs.length < 2 ^ 32) (hcalls : callsOk fs = true)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    lexGoFull .core3 ((ktreesMixedWatText P fs).toList.length + 1)
      (ktreesMixedWatText P fs).toList = some (elemToks (kMixedTrees P fs)) := by
  have hnil : ∀ m ≥ 1, lexGoFull .core3 m [] = some [] := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have h := lexFull_pieces (allMixedPieces P fs) (allMixedPieces_wf P fs hlen hcalls hn) [] []
    1 hnil
  rw [mixed_text_chars]
  have := h ((fcharsOf (allMixedPieces P fs)).length + 1) (by omega)
  simpa [all_mixed_toks] using this

/-! ## Bracketing and the reader -/

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex (brackets brackets_elems)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param (OpTreeWaxLex.Proper)

theorem proper_toks {t : Silmaril.Wasm.IntType} : ∀ {c : KTree t} (m : KMix c),
    ∀ x ∈ m.toks, OpTreeWaxLex.Proper x
  | _, .fold c, x, hx => by
    simp only [KMix.toks, List.mem_singleton] at hx
    exact hx ▸ proper_ftree c
  | _, .param _, x, hx => by
    simp only [KMix.toks, KTree.srcToks, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact .atom _
  | _, .lit _, x, hx => by
    simp only [KMix.toks, KTree.srcToks, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact .atom _
  | _, .bin _ ma mb, x, hx => by
    simp only [KMix.toks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | hx) | rfl
    · exact proper_toks ma x hx
    · exact proper_toks mb x hx
    · exact .atom _
  | _, .call _ ma mb, x, hx => by
    simp only [KMix.toks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | hx) | rfl | rfl
    · exact proper_toks ma x hx
    · exact proper_toks mb x hx
    · exact .atom _
    · exact .atom _

theorem proper_mixed_fn (P : (f : KFn) → KMix f.2) (i : Nat) (f : KFn) (name : String) :
    OpTreeWaxLex.Proper (kFnMixedTree P i f name) := by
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
  · exact proper_toks (P f) x hx

theorem bracket_mixed (P : (f : KFn) → KMix f.2) (fs : List (String × KFn)) :
    bracketExec? (elemToks (kMixedTrees P fs)) = some (doc (kMixedTrees P fs)) := by
  have hp : ∀ x ∈ kMixedTrees P fs, OpTreeWaxLex.Proper x := by
    intro x hx
    simp only [kMixedTrees, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨⟨p, i⟩, -, rfl⟩
    · exact proper_type _
    · exact proper_type _
    · exact proper_mixed_fn P i p.2 p.1
  have hgo : ∀ m ≥ 1, treesGo m [] = some ([], []) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have := brackets_elems _ (fun x hx => brackets (hp x hx)) [] [] [] 1 hgo
    ((elemToks (kMixedTrees P fs)).length + 1) (by omega)
  simp only [List.append_nil] at this
  simp only [bracketExec?, treesExec?, this]
  rfl

/-- **The production reader on the mixed text.** -/
theorem sexpWatFullExec_mixed (P : (f : KFn) → KMix f.2) (fs : List (String × KFn))
    (hlen : fs.length < 2 ^ 32) (hcalls : callsOk fs = true)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    sexpWatFullExec? .core3 (ktreesMixedWatText P fs) = some (ktreesMixedDoc P fs) := by
  have hl := lex_mixed P fs hlen hcalls hn
  have hb := bracket_mixed P fs
  have hfull : sexpWat .core3 (ktreesMixedWatText P fs) (doc (kMixedTrees P fs)) :=
    ⟨_, lexGoFull_sound .core3 _ _ _ hl, bracketExec?_sound hb⟩
  show _ = some (doc (kMixedTrees P fs))
  unfold sexpWatFullExec?
  cases hbyte : sexpWatByteExec? .core3 (ktreesMixedWatText P fs) with
  | some tree =>
    have h1 := sexpWat_of_byteExec hbyte
    have := sexpWat_functional .core3 h1 hfull
    simp only [this]
  | none =>
    simp only [hl, Option.bind_some, hb]

/-- **`textCore` on the mixed text**: the reader, then `parseSupported?`. -/
theorem textCore_mixed (P : (f : KFn) → KMix f.2) (fs : List (String × KFn))
    (hlen : fs.length < 2 ^ 32) (hcalls : callsOk fs = true)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    CoreWat.textCore (ktreesMixedWatText P fs) = some (ktreesMod fs) := by
  rw [CoreWat.textCore, sexpWatFullExec_mixed P fs hlen hcalls hn, Option.bind_some]
  exact parseSupported_ktreesMixedDoc_of_callsOk P fs hlen hcalls

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesMixedText
