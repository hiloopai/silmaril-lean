module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeSourceParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxFunc
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeSourceParse
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxText.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesWatLex

@[expose] public section

/-! # Proofs: the source-WAT expression cursor on `KTree` bodies, named calls included -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesSource

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

/-! ## Named function indices -/

theorem kFuncNames_get (n j : Nat) (hj : j < n) :
    (kFuncNames n)[j]? = some (some (Convert.funcName j)) := by
  simp [kFuncNames, hj]

theorem findIdx_kFuncNames (n j : Nat) (hj : j < n) :
    (kFuncNames n).findIdx? (· == some (Convert.funcName j)) = some j := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨by simp [kFuncNames]; omega, by simp [kFuncNames], fun k hk => ?_⟩
  have hkn : k < n := by omega
  simp only [kFuncNames, List.getElem_map, List.getElem_range, beq_iff_eq, Option.some.injEq]
  intro h
  exact absurd (funcName_inj h) (by omega)

theorem index_funcName (n j : Nat) (hj : j < n) (hn : n ≤ 2 ^ 32) :
    (Source.index? (k := .func) (kFuncNames n) (.atom (.id (Convert.funcName j)))).map
      Subtype.val = some ⟨⟨j, by omega⟩⟩ := by
  have hj32 : j < 2 ^ 32 := by omega
  unfold Source.index?
  simp only [findIdx_kFuncNames n j hj, bind, Option.bind, Wasm.Idx.ofNat?, hj32, ↓reduceDIte]
  split
  · rfl
  · rename_i h
    exact absurd (by simpa [Wasm.Idx.toNat] using kFuncNames_get n j hj) h

theorem idx_eq (j : Nat) (hj : j < 2 ^ 32) : Convert.idx j = ⟨j, hj⟩ := by
  simp only [Convert.idx]
  congr
  exact Nat.mod_eq_of_lt hj

theorem plain_call (I : IdCtx) (n j : Nat) (hF : I.funcs = kFuncNames n) (hj : j < n)
    (hn : n ≤ 2 ^ 32) (rest : List Text.SExp) :
    ((Source.plain? I (.atom (.sym "call") :: .atom (.id (Convert.funcName j)) :: rest)).map
      fun p => (p.instruction, p.rest)) = some (.call ⟨Convert.idx j⟩, rest) := by
  show ((Source.unaryIndex? I "call" I.funcs .call Plain.call
    (.atom (.id (Convert.funcName j))) rest).map fun p => (p.instruction, p.rest)) = _
  rw [OpTreeSourceParse.unaryIndex_map, hF, idx_eq j (by omega)]
  have := index_funcName n j hj hn
  revert this
  cases Source.index? (k := .func) (kFuncNames n) (.atom (.id (Convert.funcName j))) <;> simp

/-! ## The cursor -/

theorem code_length_le {t : IntType} : ∀ c : KTree t, c.code.length ≤ c.srcToks.length
  | .param k => by simp [KTree.code, KTree.srcToks]
  | .lit b => by simp [KTree.code, KTree.srcToks]
  | .bin o a b => by
    have ha := code_length_le a
    have hb := code_length_le b
    simp only [KTree.code, KTree.srcToks, List.length_append, List.length_singleton]
    omega
  | .call j a b => by
    have ha := code_length_le a
    have hb := code_length_le b
    simp only [KTree.code, KTree.srcToks, List.length_append, List.length_cons, List.length_nil]
    omega

open OpTreeWaxFunc in
/-- **The plain cursor**: a tree's body tokens are read as exactly its code, then the rest. -/
theorem kcursor (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (n : Nat)
    (hF : I.funcs = kFuncNames n) (hn : n ≤ 2 ^ 32) (t : IntType) :
    ∀ (c : KTree t), c.callsBelow n = true → ∀ (f : Nat) (rest : List Text.SExp),
      c.srcToks.length ≤ f →
      (Source.exprFuel? f I (c.srcToks ++ rest)).map Subtype.val =
        (Source.exprFuel? (f - c.code.length) I rest).map fun d => c.code ++ d.1
  | .param k, _, f, rest, hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [KTree.srcToks] at hf; omega⟩
    rw [show (KTree.param (t := t) k).srcToks ++ rest = .atom (.sym "local.get") ::
      ([.atom (.id (Convert.localName k.val))] ++ rest) from rfl,
      pgroup_step f' I "local.get" _ rest _ (by decide)
        (Decompile.Param.plain_leaf I h t k rest)]
    simp [KTree.code]
  | .lit b, _, f, rest, hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [KTree.srcToks] at hf; omega⟩
    rw [show (KTree.lit (t := t) b).srcToks ++ rest = .atom (.sym (constKw t)) ::
      ([.atom (.sym (Literal.intSpelling b))] ++ rest) from rfl,
      pgroup_step f' I (constKw t) _ rest _ (CTreeSourceParse.constKw_ne t)
        (CTreeSourceParse.plain_const I t b rest)]
    simp [KTree.code]
  | .bin o a b, hc, f, rest, hf => by
    simp only [KTree.callsBelow, Bool.and_eq_true] at hc
    have hla := code_length_le a
    have hlb := code_length_le b
    simp only [KTree.srcToks, List.length_append, List.length_singleton] at hf
    have e1 : (KTree.bin o a b).srcToks ++ rest =
        a.srcToks ++ (b.srcToks ++ (.atom (.sym (opKeyword t o)) :: rest)) := by
      simp [KTree.srcToks]
    rw [e1, kcursor I h n hF hn t a hc.1 f _ (by omega), pmap_prefix,
      kcursor I h n hF hn t b hc.2 (f - a.code.length) _ (by omega)]
    obtain ⟨g, hg⟩ : ∃ g, f - a.code.length - b.code.length = g + 1 :=
      ⟨f - a.code.length - b.code.length - 1, by omega⟩
    rw [hg, pmap_prefix (pre := b.code),
      show (.atom (.sym (opKeyword t o)) :: rest : List Text.SExp) =
        .atom (.sym (opKeyword t o)) :: ([] ++ rest) from rfl,
      pgroup_step g I (opKeyword t o) [] rest _ (OpTreeSourceParse.opKeyword_ne t o)
        (Decompile.Param.plain_op I t o rest)]
    have e2 : f - (KTree.bin o a b).code.length = g := by
      simp only [KTree.code, List.length_append, List.length_singleton]; omega
    rw [e2]
    cases Source.exprFuel? g I rest <;> simp [KTree.code]
  | .call j a b, hc, f, rest, hf => by
    simp only [KTree.callsBelow, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hla := code_length_le a
    have hlb := code_length_le b
    simp only [KTree.srcToks, List.length_append, List.length_cons, List.length_nil] at hf
    have e1 : (KTree.call j a b).srcToks ++ rest =
        a.srcToks ++ (b.srcToks ++ (.atom (.sym "call") ::
          ([.atom (.id (Convert.funcName j))] ++ rest))) := by
      simp [KTree.srcToks]
    rw [e1, kcursor I h n hF hn t a hc.1.2 f _ (by omega), pmap_prefix,
      kcursor I h n hF hn t b hc.2 (f - a.code.length) _ (by omega)]
    obtain ⟨g, hg⟩ : ∃ g, f - a.code.length - b.code.length = g + 1 :=
      ⟨f - a.code.length - b.code.length - 1, by omega⟩
    rw [hg, pmap_prefix (pre := b.code),
      pgroup_step g I "call" _ rest _ (by decide) (plain_call I n j hF hc.1.1 hn rest)]
    have e2 : f - (KTree.call j a b).code.length = g := by
      simp only [KTree.code, List.length_append, List.length_singleton]; omega
    rw [e2]
    cases Source.exprFuel? g I rest <;> simp [KTree.code]

open OpTreeSourceParse in
/-- **The plain expression read**: `Source.expr?` reads a tree's body tokens as its code, with
named calls resolved through `kFuncNames n`. -/
theorem kexpr_srcToks (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (n : Nat)
    (hF : I.funcs = kFuncNames n) (hn : n ≤ 2 ^ 32) (t : IntType) (c : KTree t)
    (hc : c.callsBelow n = true) : (Source.expr? I c.srcToks).map Subtype.val = some c.code := by
  unfold Source.expr?
  have hFo := foldl_ge c.srcToks 1
  have hl := code_length_le c
  have := kcursor I h n hF hn t c hc (c.srcToks.foldl (fun n x => n + syntaxNodes x + 1) 1) []
    (by omega)
  rw [List.append_nil] at this
  rw [this]
  obtain ⟨g, hg⟩ : ∃ g, c.srcToks.foldl (fun n x => n + syntaxNodes x + 1) 1 - c.code.length =
      g + 1 :=
    ⟨c.srcToks.foldl (fun n x => n + syntaxNodes x + 1) 1 - c.code.length - 1, by omega⟩
  rw [hg, show Source.exprFuel? (g + 1) I [] = some ⟨[], .nil⟩ by rw [Source.exprFuel?]]
  simp

/-! ## The document's body atoms are the source tokens -/

open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat in
theorem classify_sym (w : String) (h : ∀ c ∈ w.toList.head?, c ≠ '$') :
    classify w.toList = .sym w := by
  unfold classify
  split
  · rename_i c d ds hc
    have hc' : c ≠ '$' := h c (by rw [hc]; rfl)
    simp only [hc', ↓reduceIte, String.ofList_toList]
  · simp

theorem opKeyword_eq (t : IntType) (o : IntBinOp) : Wat.binOp (tnum t o) = opKeyword t o := by
  cases t <;> cases o <;> (try rename_i s; cases s) <;> decide

open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat in
theorem flatAtoms_ktcode {t : IntType} : ∀ c : KTree t, flatAtoms kWords c.tcode = c.srcToks
  | .param ⟨0, _⟩ => by
    simp only [flatAtoms, KTree.tcode, KTree.srcToks, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, kWords, straightWords, OpTreeSourceParse.localName_zero]
    decide
  | .param ⟨1, _⟩ => by
    simp only [flatAtoms, KTree.tcode, KTree.srcToks, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, kWords, straightWords, OpTreeSourceParse.localName_one]
    decide
  | .lit b => by
    have hc : ∀ c ∈ (Literal.intSpelling b).toList.head?, c ≠ '$' := by
      intro c hc h
      have := (intSpelling_chars b).2 c (List.mem_of_mem_head? hc)
      subst h
      simp at this
    cases t <;>
      simp [flatAtoms, KTree.tcode, KTree.srcToks, kWords, straightWords, tconst, constKw,
        classify_sym _ hc] <;> decide
  | .bin o a b => by
    have ha := flatAtoms_ktcode a
    have hb := flatAtoms_ktcode b
    simp only [flatAtoms] at ha hb
    simp only [flatAtoms, KTree.tcode, List.flatMap_append, KTree.srcToks, ha, hb]
    have hk : ∀ c ∈ (opKeyword t o).toList.head?, c ≠ '$' := by
      cases t <;> cases o <;> (try rename_i s; cases s) <;> decide
    simp [kWords, straightWords, opKeyword_eq, classify_sym (opKeyword t o) hk]
  | .call j a b => by
    have ha := flatAtoms_ktcode a
    have hb := flatAtoms_ktcode b
    simp only [flatAtoms] at ha hb
    simp only [flatAtoms, KTree.tcode, List.flatMap_append, KTree.srcToks, ha, hb]
    have h1 := KTreesWatLex.classify_dollar _ (KTreesWatLex.funcName_ne j)
    rw [← KTreesWatLex.idSpelling_funcName] at h1
    have h2 : classify ['c', 'a', 'l', 'l'] = .sym "call" := by decide
    simp only [kWords, tcall, Wat.idx]
    simp [h1, h2]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesSource
