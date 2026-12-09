module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DWatLex.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDWatLex
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDResolve
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxFunc
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeSourceParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesSource
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesField
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesWatModule
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxContext
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxModule
public import Silmaril.Wasm.Wax.Full.CoreWat.Defs

@[expose] public section

/-! # Proofs: the source-WAT read of the declared-local document

* **Named locals.** `index_localName` resolves `$x_k` to `k` in `dNames n`, the context
  `x_0, …, x_{n-1}`; `plain_get` and `plain_set` give the `local.get`/`local.set` steps.
* **The body.** `dtcursor` (trees), `wcursor` and `wscursor` (writes) and `dexpr`:
  `Source.expr?` reads the body tokens `dToks f` as exactly `DResolveP.dCode f`.
  `flatAtoms_dTcode` says the document's body atoms are those tokens.
* **The field.**
  * `header_d`: the header splits off any number of `(local $x_k T)` lists.
  * `local_d`/`locals_d`, `params_d`, `results_d` and `typeUse_d`.
  * `func_d`: the plain `func?`. `inlineImport_d` and `field_dFn`: the production dispatch.
  * `hint_dFn`: the hint pass.
* **The module.** `module_d` assembles contexts, orders and resolves, and builds `dMod f`.
  Then come `parseSupported_d` and, with `DWatLex`, `textCore_renderModule_dLowered`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DWatModule

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc (pgroup_step pmap_prefix)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse
  (unaryIndex_map opKeyword_ne code_length_le foldl_ge)

/-! ## Named locals -/

/-- The local names `x_0, …, x_{n-1}`. -/
def dNames (n : Nat) : List (Option String) :=
  (List.range n).map fun j => some (Convert.localName j)

theorem findIdx_dNames (n k : Nat) (hk : k < n) :
    (dNames n).findIdx? (· == some (Convert.localName k)) = some k := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨by simp [dNames]; omega, by simp [dNames], fun j hj => ?_⟩
  have hjn : j < n := by omega
  simp only [dNames, List.getElem_map, List.getElem_range, beq_iff_eq, Option.some.injEq]
  intro h
  exact absurd (DResolveP.localName_inj h) (by omega)

theorem dNames_get (n k : Nat) (hk : k < n) :
    (dNames n)[k]? = some (some (Convert.localName k)) := by
  simp [dNames, hk]

theorem index_localName (n k : Nat) (hk : k < n) (hn : n ≤ 2 ^ 32) :
    (Source.index? (k := .local) (dNames n) (.atom (.id (Convert.localName k)))).map
      Subtype.val = some ⟨⟨k, by omega⟩⟩ := by
  have hk32 : k < 2 ^ 32 := by omega
  unfold Source.index?
  simp only [findIdx_dNames n k hk, bind, Option.bind, Wasm.Idx.ofNat?, hk32, ↓reduceDIte]
  split
  · rfl
  · rename_i h
    exact absurd (by simpa [Wasm.Idx.toNat] using dNames_get n k hk) h

theorem plain_get (I : IdCtx) (n k : Nat) (hI : I.locals = dNames n) (hk : k < n)
    (hn : n ≤ 2 ^ 32) (rest : List Text.SExp) :
    ((Source.plain? I (.atom (.sym "local.get") :: .atom (.id (Convert.localName k)) :: rest)).map
      fun p => (p.instruction, p.rest)) = some (.localGet ⟨⟨k, by omega⟩⟩, rest) := by
  show ((Source.unaryIndex? I "local.get" I.locals .localGet Plain.localGet
    (.atom (.id (Convert.localName k))) rest).map fun p => (p.instruction, p.rest)) = _
  rw [unaryIndex_map, hI]
  have := index_localName n k hk hn
  revert this
  cases Source.index? (k := .local) (dNames n) (.atom (.id (Convert.localName k))) <;> simp

theorem plain_set (I : IdCtx) (n k : Nat) (hI : I.locals = dNames n) (hk : k < n)
    (hn : n ≤ 2 ^ 32) (rest : List Text.SExp) :
    ((Source.plain? I (.atom (.sym "local.set") :: .atom (.id (Convert.localName k)) :: rest)).map
      fun p => (p.instruction, p.rest)) = some (.localSet ⟨⟨k, by omega⟩⟩, rest) := by
  show ((Source.unaryIndex? I "local.set" I.locals .localSet Plain.localSet
    (.atom (.id (Convert.localName k))) rest).map fun p => (p.instruction, p.rest)) = _
  rw [unaryIndex_map, hI]
  have := index_localName n k hk hn
  revert this
  cases Source.index? (k := .local) (dNames n) (.atom (.id (Convert.localName k))) <;> simp

/-! ## The cursor -/

/-- **The tree cursor** in a context whose locals are `x_0, …, x_{n-1}`, `2 ≤ n`. -/
theorem dtcursor (I : IdCtx) (n : Nat) (hI : I.locals = dNames n) (h2 : 2 ≤ n)
    (hn : n ≤ 2 ^ 32) (t : IntType) :
    ∀ (e : OpTree) (f : Nat) (rest : List Text.SExp), (e.srcToks t).length ≤ f →
      (Source.exprFuel? f I (e.srcToks t ++ rest)).map Subtype.val =
        (Source.exprFuel? (f - (e.code t).length) I rest).map fun d => e.code t ++ d.1
  | .param k, f, rest, hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [OpTree.srcToks] at hf; omega⟩
    rw [show (OpTree.param k).srcToks t ++ rest = .atom (.sym "local.get") ::
      ([.atom (.id (Convert.localName k.val))] ++ rest) from rfl,
      pgroup_step f' I "local.get" _ rest _ (by decide)
        (plain_get I n k.val hI (by omega) hn rest)]
    simp [OpTree.code]
  | .bin o a b, f, rest, hf => by
    have hla := code_length_le t a
    have hlb := code_length_le t b
    simp only [OpTree.srcToks, List.length_append, List.length_singleton] at hf
    have e1 : (OpTree.bin o a b).srcToks t ++ rest =
        a.srcToks t ++ (b.srcToks t ++ (.atom (.sym (opKeyword t o)) :: rest)) := by
      simp [OpTree.srcToks]
    rw [e1, dtcursor I n hI h2 hn t a f _ (by omega), pmap_prefix,
      dtcursor I n hI h2 hn t b (f - (a.code t).length) _ (by omega)]
    obtain ⟨g, hg⟩ : ∃ g, f - (a.code t).length - (b.code t).length = g + 1 :=
      ⟨f - (a.code t).length - (b.code t).length - 1, by omega⟩
    rw [hg, pmap_prefix (pre := b.code t),
      show (.atom (.sym (opKeyword t o)) :: rest : List Text.SExp) =
        .atom (.sym (opKeyword t o)) :: ([] ++ rest) from rfl,
      pgroup_step g I (opKeyword t o) [] rest _ (opKeyword_ne t o)
        (Decompile.Param.plain_op I t o rest)]
    have e2 : f - ((OpTree.bin o a b).code t).length = g := by
      simp only [OpTree.code, List.length_append, List.length_singleton]; omega
    rw [e2]
    cases Source.exprFuel? g I rest <;> simp [OpTree.code]

/-- A write's source tokens: the tree's, then `local.set $x_k`. -/
def wToks (t : IntType) {n : Nat} (w : Fin n × OpTree) : List Text.SExp :=
  w.2.srcToks t ++ [.atom (.sym "local.set"), .atom (.id (Convert.localName w.1.val))]

/-- The body's source tokens. -/
def dToks (f : DFn) : List Text.SExp :=
  f.ws.flatMap (wToks f.t) ++ [.atom (.sym "local.get"), .atom (.id (Convert.localName f.r.val))]

theorem wC_length (t : IntType) {n : Nat} (w : Fin n × OpTree) :
    (DResolveP.wC t w).length ≤ (wToks t w).length := by
  have := code_length_le t w.2
  simp [DResolveP.wC, wToks]; omega

/-- **The write cursor.** -/
theorem wcursor (I : IdCtx) (n : Nat) (hI : I.locals = dNames n) (h2 : 2 ≤ n)
    (hn : n ≤ 2 ^ 32) (t : IntType) (w : Fin n × OpTree) (f : Nat) (rest : List Text.SExp)
    (hf : (wToks t w).length ≤ f) :
    (Source.exprFuel? f I (wToks t w ++ rest)).map Subtype.val =
      (Source.exprFuel? (f - (DResolveP.wC t w).length) I rest).map
        fun d => DResolveP.wC t w ++ d.1 := by
  have hla := code_length_le t w.2
  simp only [wToks, List.length_append, List.length_cons, List.length_nil] at hf
  rw [show wToks t w ++ rest = w.2.srcToks t ++ (.atom (.sym "local.set") ::
      ([.atom (.id (Convert.localName w.1.val))] ++ rest)) by simp [wToks],
    dtcursor I n hI h2 hn t w.2 f _ (by omega), pmap_prefix]
  obtain ⟨g, hg⟩ : ∃ g, f - (w.2.code t).length = g + 1 := ⟨f - (w.2.code t).length - 1, by omega⟩
  rw [hg, pgroup_step g I "local.set" _ rest _ (by decide)
    (plain_set I n w.1.val hI w.1.isLt hn rest)]
  have e2 : f - (DResolveP.wC t w).length = g := by
    simp only [DResolveP.wC, List.length_append, List.length_singleton]; omega
  rw [e2]
  cases Source.exprFuel? g I rest <;>
    simp [DResolveP.wC, DResolveP.idx_of_lt (show w.1.val < 2 ^ 32 by omega)]

/-- **The writes' cursor.** -/
theorem wscursor (I : IdCtx) (n : Nat) (hI : I.locals = dNames n) (h2 : 2 ≤ n)
    (hn : n ≤ 2 ^ 32) (t : IntType) :
    ∀ (ws : List (Fin n × OpTree)) (f : Nat) (rest : List Text.SExp),
      (ws.flatMap (wToks t)).length ≤ f →
      (Source.exprFuel? f I (ws.flatMap (wToks t) ++ rest)).map Subtype.val =
        (Source.exprFuel? (f - (ws.flatMap (DResolveP.wC t)).length) I rest).map
          fun d => ws.flatMap (DResolveP.wC t) ++ d.1
  | [], f, rest, _ => by
    rw [show ([] : List (Fin n × OpTree)).flatMap (wToks t) ++ rest = rest from rfl]
    simp only [List.flatMap_nil, List.length_nil, Nat.sub_zero, List.nil_append]
  | w :: ws, f, rest, hf => by
    have hw := wC_length t w
    simp only [List.flatMap_cons, List.length_append] at hf ⊢
    rw [show (w :: ws).flatMap (wToks t) ++ rest = wToks t w ++ (ws.flatMap (wToks t) ++ rest)
      by simp, wcursor I n hI h2 hn t w f _ (by omega), pmap_prefix,
      wscursor I n hI h2 hn t ws (f - (DResolveP.wC t w).length) rest (by omega)]
    rw [show f - (DResolveP.wC t w).length - (ws.flatMap (DResolveP.wC t)).length =
      f - ((DResolveP.wC t w).length + (ws.flatMap (DResolveP.wC t)).length) by omega]
    cases Source.exprFuel? (f - ((DResolveP.wC t w).length +
      (ws.flatMap (DResolveP.wC t)).length)) I rest <;> simp

theorem wsC_length (t : IntType) {n : Nat} :
    ∀ ws : List (Fin n × OpTree),
      (ws.flatMap (DResolveP.wC t)).length ≤ (ws.flatMap (wToks t)).length
  | [] => le_refl _
  | w :: ws => by
    have := wC_length t w
    have := wsC_length t ws
    simp only [List.flatMap_cons, List.length_append]; omega

/-- **The body read**: `Source.expr?` reads the body's tokens as exactly `dCode f`. -/
theorem dexpr (I : IdCtx) (f : DFn) (hI : I.locals = dNames (2 + f.nl)) :
    (Source.expr? I (dToks f)).map Subtype.val = some (DResolveP.dCode f) := by
  have hn : 2 + f.nl ≤ 2 ^ 32 := by have := f.bounded; omega
  unfold Source.expr?
  have hF := foldl_ge (dToks f) 1
  have hl := wsC_length f.t f.ws
  set F := (dToks f).foldl (fun n x => n + syntaxNodes x + 1) 1
  have hlen : (dToks f).length = (f.ws.flatMap (wToks f.t)).length + 2 := by simp [dToks]
  rw [dToks, wscursor I _ hI (by omega) hn f.t f.ws F _ (by omega)]
  obtain ⟨g, hg⟩ : ∃ g, F - (f.ws.flatMap (DResolveP.wC f.t)).length = g + 1 :=
    ⟨F - (f.ws.flatMap (DResolveP.wC f.t)).length - 1, by omega⟩
  rw [hg, show ([.atom (.sym "local.get"), .atom (.id (Convert.localName f.r.val))] :
      List Text.SExp) = .atom (.sym "local.get") ::
        ([.atom (.id (Convert.localName f.r.val))] ++ []) from rfl, pmap_prefix,
    pgroup_step g I "local.get" _ [] _ (by decide)
      (plain_get I _ f.r.val hI f.r.isLt hn [])]
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  rw [show Source.exprFuel? (g' + 1) I [] = some ⟨[], .nil⟩ by rw [Source.exprFuel?]]
  simp [DResolveP.dCode, DResolveP.idx_of_lt (show f.r.val < 2 ^ 32 by omega)]

/-! ## The document's body atoms are the source tokens -/

open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat in
theorem idx_atom (k : Nat) :
    classify (Wat.idx (.id (Convert.localName k))).toList = .id (Convert.localName k) := by
  simp only [Wat.idx, DWatLex.idSpelling_localName]
  exact KTreesWatLex.classify_dollar _ (DWatLex.localName_ne k)

theorem dWords_get (x : Target.TIdx) : dWords (.localGet x) = ["local.get", Wat.idx x] := rfl
theorem dWords_set (x : Target.TIdx) : dWords (.localSet x) = ["local.set", Wat.idx x] := rfl
theorem dWords_bin (op : Target.NumOp Target.IntBinOp Target.FloatBinOp) :
    dWords (.binOp op) = [Wat.binOp op] := rfl

open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat in
theorem classify_get :
    classify ['l', 'o', 'c', 'a', 'l', '.', 'g', 'e', 't'] = .sym "local.get" := by
  decide

open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat in
theorem classify_set :
    classify ['l', 'o', 'c', 'a', 'l', '.', 's', 'e', 't'] = .sym "local.set" := by
  decide

open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat in
theorem flatAtoms_tcode (t : IntType) :
    ∀ e : OpTree, flatAtoms dWords (e.tcode t) = e.srcToks t
  | .param k => by
    simp [flatAtoms, OpTree.tcode, OpTree.srcToks, dWords_get, idx_atom, classify_get]
  | .bin o a b => by
    have ha := flatAtoms_tcode t a
    have hb := flatAtoms_tcode t b
    simp only [flatAtoms] at ha hb
    simp only [flatAtoms, OpTree.tcode, List.flatMap_append, OpTree.srcToks, ha, hb]
    have hk : ∀ c ∈ (opKeyword t o).toList.head?, c ≠ '$' := by
      cases t <;> cases o <;> (try rename_i s; cases s) <;> decide
    simp [dWords_bin, KTreesSource.opKeyword_eq, KTreesSource.classify_sym (opKeyword t o) hk]

open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat in
theorem flatAtoms_dTcode (f : DFn) : flatAtoms dWords (dTcode f) = dToks f := by
  have hw : ∀ w : Fin (2 + f.nl) × OpTree,
      flatAtoms dWords (DResolveP.wT f.t w) = wToks f.t w := by
    intro w
    have := flatAtoms_tcode f.t w.2
    simp only [flatAtoms] at this
    simp [DResolveP.wT, flatAtoms, List.flatMap_append, this, wToks, dWords_set, idx_atom,
      classify_set]
  rw [DResolveP.dTcode_eq, dToks]
  have hf : flatAtoms dWords (f.ws.flatMap (DResolveP.wT f.t)) = f.ws.flatMap (wToks f.t) := by
    simp only [flatAtoms, List.flatMap_assoc] at hw ⊢
    exact List.flatMap_congr fun w _ => hw w
  simp only [flatAtoms] at hf
  simp [flatAtoms, List.flatMap_append, hf, dWords_get, idx_atom, classify_get]

/-! ## The header -/

open Silmaril.Formats.SExpEncoding

/-- The declared locals' trees. -/
def dLocalTrees (f : DFn) : List SExp := (List.range f.nl).map fun j => dLocalTree f.t (2 + j)

/-- The function field's header. -/
def dFuncHeader (f : DFn) : Source.Header :=
  ⟨some "f_0", [listOf [.atom (.sym "export"), .atom (.str "run".toUTF8.data.toList)]],
    some (listOf [.atom (.sym "type"), .atom (.id "t_0")]),
    [listOf [.atom (.sym "param"), .atom (.id (Convert.localName 0)), .atom (.sym (typeWord f.t))],
      listOf [.atom (.sym "param"), .atom (.id (Convert.localName 1)),
        .atom (.sym (typeWord f.t))]],
    [listOf [.atom (.sym "result"), .atom (.sym (typeWord f.t))]], dLocalTrees f, dToks f⟩

theorem dFnTree_eq (f : DFn) : dFnTree f = listOf (dFnHead f.t ++ dLocalTrees f ++ dToks f) := by
  rw [dFnTree, flatAtoms_dTcode]; rfl

theorem dToks_atoms (f : DFn) : ∀ x ∈ dToks f, ∃ a, x = .atom a := by
  have ht : ∀ e : OpTree, ∀ x ∈ e.srcToks f.t, ∃ a, x = .atom a := by
    intro e
    induction e with
    | param k =>
      intro x hx; simp [OpTree.srcToks] at hx; rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
    | bin o a b iha ihb =>
      intro x hx
      simp only [OpTree.srcToks, List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | hx) | rfl
      · exact iha x hx
      · exact ihb x hx
      · exact ⟨_, rfl⟩
  intro x hx
  simp only [dToks, wToks, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with ⟨w, -, (hx | rfl | rfl)⟩ | rfl | rfl
  · exact ht w.2 x hx
  all_goals exact ⟨_, rfl⟩

theorem headed_local (kw : String) (t : IntType) (k : Nat) :
    Source.headed kw (dLocalTree t k) = ("local" == kw) := by
  simp [-listOf_cons, Source.headed, dLocalTree, toList?_listOf]

/-- Before the locals, a keyword other than `local` heads nothing in `locals ++ body`. -/
theorem takeWhile_LB (f : DFn) (kw : String) (hkw : kw ≠ "local") :
    (dLocalTrees f ++ dToks f).takeWhile (Source.headed kw) = [] := by
  cases hL : dLocalTrees f with
  | cons x xs =>
    have : x ∈ dLocalTrees f := by rw [hL]; simp
    simp only [dLocalTrees, List.mem_map] at this
    obtain ⟨j, -, rfl⟩ := this
    simp [headed_local, Ne.symm hkw]
  | nil =>
    simp only [List.nil_append]
    cases hB : dToks f with
    | nil => rfl
    | cons y ys =>
      obtain ⟨a, rfl⟩ := dToks_atoms f y (by rw [hB]; simp)
      simp [Source.headed, toList?]

theorem takeWhile_local (f : DFn) :
    (dLocalTrees f ++ dToks f).takeWhile (Source.headed "local") = dLocalTrees f := by
  rw [List.takeWhile_append_of_pos (fun x hx => by
    simp only [dLocalTrees, List.mem_map] at hx
    obtain ⟨j, -, rfl⟩ := hx
    simp [headed_local])]
  cases hB : dToks f with
  | nil => simp
  | cons y ys =>
    obtain ⟨a, rfl⟩ := dToks_atoms f y (by rw [hB]; simp)
    simp [Source.headed, toList?]

theorem header_d (f : DFn) :
    Source.header? "func" (dFnTree f) = some (dFuncHeader f) := by
  rw [dFnTree_eq, Source.header?, toList?_listOf]
  have h1 := takeWhile_LB f "result" (by decide)
  have h2 := takeWhile_local f
  simp [-listOf_cons, dFnHead, Source.stripId, Source.headed, toList?_listOf, h1, h2,
    dFuncHeader]
  rw [show 3 + (dLocalTrees f).length = (dLocalTrees f).length + 1 + 1 + 1 by omega]
  simp

/-! ## The function field -/

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesField (list_listOf)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatModule (mapCertified_map)

theorem localName_zero : Convert.localName 0 = "x_0" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

theorem localName_one : Convert.localName 1 = "x_1" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

theorem local_d (I : IdCtx) (t : IntType) (k : Nat) :
    (Source.local? I (dLocalTree t k)).map Subtype.val =
      some [(.num (.int t), some (Convert.localName k))] := by
  simp only [Source.local?, dLocalTree, list_listOf]
  cases t <;> rfl

theorem flat_singletons {α β : Type} (g : α → β) :
    ∀ xs : List α, (xs.map fun j => [g j]).flatten = xs.map g
  | [] => rfl
  | x :: xs => by simp [flat_singletons g xs]

theorem dLocalsOut_length (f : DFn) :
    (((List.range f.nl).map fun j => [((.num (.int f.t) : Wasm.ValType),
      some (Convert.localName (2 + j)))]).flatten).length < 2 ^ 32 := by
  have := f.bounded
  rw [flat_singletons (fun j => ((.num (.int f.t) : Wasm.ValType),
    some (Convert.localName (2 + j))))]
  simp; omega

theorem locals_d (I : IdCtx) (f : DFn) :
    (Source.concat? (Source.local? I) (dLocalTrees f)).map Subtype.val =
      some ((List.range f.nl).map fun j => ((.num (.int f.t) : Wasm.ValType),
        some (Convert.localName (2 + j)))) := by
  have hm := mapCertified_map (Source.local? I) (fun j => dLocalTree f.t (2 + j))
    (fun j => [((.num (.int f.t) : Wasm.ValType), some (Convert.localName (2 + j)))])
    (List.range f.nl)
    (fun j _ => local_d I f.t (2 + j))
  obtain ⟨⟨_, pa⟩, ha, hv⟩ := Option.map_eq_some_iff.mp hm
  change _ = _ at hv
  subst hv
  have hl := dLocalsOut_length f
  simp only [Source.concat?, dLocalTrees, ha, Option.bind_eq_bind, Option.bind_some, hl,
    dite_true, Option.map_some]
  rw [flat_singletons]

theorem params_d (I : IdCtx) (f : DFn) :
    (Source.concat? (Source.param? I) (dFuncHeader f).params).map Subtype.val =
      some [(.num (.int f.t), some "x_0"), (.num (.int f.t), some "x_1")] := by
  simp only [dFuncHeader]
  rw [localName_zero, localName_one]
  cases f.t <;> rfl

theorem results_d (I : IdCtx) (f : DFn) :
    (Source.concat? (Source.result? I) (dFuncHeader f).results).map Subtype.val =
      some [.num (.int f.t)] := by
  simp only [dFuncHeader]
  cases f.t <;> rfl

/-- **The numeric type use** `(type $t_0)` with the two named parameters and the result. -/
theorem typeUse_d (I : IdCtx) (ts : List (Option String)) (f : DFn)
    (hT : I.types = some "t_0" :: ts)
    (hF : functionType? I ⟨⟨0, by decide⟩⟩ =
      some ⟨[.num (.int f.t), .num (.int f.t)], [.num (.int f.t)]⟩) :
    (Source.typeUse? I (dFuncHeader f)).map (fun tu => (tu.index, tu.parameters, tu.uses)) =
      some (⟨⟨0, by decide⟩⟩, [some "x_0", some "x_1"], []) := by
  obtain ⟨⟨_, ps⟩, hps, rfl⟩ := Option.map_eq_some_iff.mp (params_d I f)
  obtain ⟨⟨_, rs⟩, hrs, rfl⟩ := Option.map_eq_some_iff.mp (results_d I f)
  have hi0 : (Source.index? (k := .type_) I.types (.atom (.id "t_0"))).map Subtype.val =
      some ⟨⟨0, by decide⟩⟩ := by rw [hT]; rfl
  obtain ⟨⟨_, pi⟩, hi, rfl⟩ := Option.map_eq_some_iff.mp hi0
  have hok : ({ locals := [some "x_0", some "x_1"] } : IdCtx).Ok := by decide
  have hF' : functionType? I { value := 0 } =
      some ⟨[.num (.int f.t), .num (.int f.t)], [.num (.int f.t)]⟩ := hF
  simp only [Source.typeUse?]
  simp only [hps, hrs]
  simp only [dFuncHeader]
  simp only [list_listOf]
  simp [hi, hF', hok, Source.ensure]

/-- The function field's declarations: the function, then its export. -/
def dFnDecls (f : DFn) : List Text.Core.Decl :=
  .func ⟨⟨⟨0, by decide⟩⟩, List.replicate f.nl (.num (.int f.t)), DResolveP.dCode f⟩ ::
    Text.Core.selfExports ["run"]

theorem dNames_two_add (n : Nat) :
    dNames (2 + n) = [some "x_0", some "x_1"] ++
      (List.range n).map fun j => some (Convert.localName (2 + j)) := by
  rw [dNames, List.range_add, show List.range 2 = [0, 1] from rfl]
  simp [localName_zero, localName_one, Function.comp_def]

/-- **The plain function field.** `Source.func?` reads the declared-local field as its
declarations. Source checks: the type names and type `0` of `I` (`hT`, `hF`), no enclosing
locals (`hL`), and the body context well formed (`hOk`). -/
theorem func_d (I : IdCtx) (ts : List (Option String)) (f : DFn)
    (hT : I.types = some "t_0" :: ts)
    (hF : functionType? I ⟨⟨0, by decide⟩⟩ =
      some ⟨[.num (.int f.t), .num (.int f.t)], [.num (.int f.t)]⟩)
    (hL : I.locals = []) (hOk : (I ++ { locals := dNames (2 + f.nl) }).Ok) :
    (Source.func? I (dFnTree f)).map Subtype.val =
      some (dFnDecls f, { funcs := [some "f_0"] }, []) := by
  obtain ⟨⟨_, pn⟩, hnm, hnv⟩ := Option.map_eq_some_iff.mp (exports_k "run")
  change _ = ["run"] at hnv
  subst hnv
  obtain ⟨⟨ti, tp, tus, tsd⟩, htu, htuv⟩ :=
    Option.map_eq_some_iff.mp (typeUse_d I ts f hT hF)
  simp only [Prod.mk.injEq] at htuv
  obtain ⟨rfl, rfl, rfl⟩ := htuv
  obtain ⟨⟨_, pl⟩, hls, hlv⟩ := Option.map_eq_some_iff.mp (locals_d I f)
  change _ = (List.range f.nl).map (fun j => ((.num (.int f.t) : Wasm.ValType),
    some (Convert.localName (2 + j)))) at hlv
  subst hlv
  have hctx : [some "x_0", some "x_1"] ++ ((List.range f.nl).map (fun j =>
      ((.num (.int f.t) : Wasm.ValType), some (Convert.localName (2 + j))))).map Prod.snd =
      dNames (2 + f.nl) := by
    rw [dNames_two_add]; simp [Function.comp_def]
  have hJL : (I ++ { locals := [some "x_0", some "x_1"] ++ ((List.range f.nl).map (fun j =>
      ((.num (.int f.t) : Wasm.ValType), some (Convert.localName (2 + j))))).map Prod.snd }).locals
      =
      dNames (2 + f.nl) := by
    change I.locals ++ _ = _
    rw [hL, hctx]; rfl
  have hOk' : (I ++ { locals := [some "x_0", some "x_1"] ++ ((List.range f.nl).map (fun j =>
      ((.num (.int f.t) : Wasm.ValType),
        some (Convert.localName (2 + j))))).map Prod.snd }).Ok := by
    rw [hctx]; exact hOk
  obtain ⟨⟨v, pd⟩, hd, hv⟩ := Option.map_eq_some_iff.mp (dexpr _ f hJL)
  change v = DResolveP.dCode f at hv
  subst v
  have hd' : Source.expr?
      (I ++ { locals := [some "x_0", some "x_1"] ++ ((List.range f.nl).map (fun j =>
        ((.num (.int f.t) : Wasm.ValType), some (Convert.localName (2 + j))))).map Prod.snd })
      (dFuncHeader f).body = some ⟨DResolveP.dCode f, pd⟩ := hd
  have hnm' : Source.exports? (dFuncHeader f).exports = some ⟨["run"], pn⟩ := hnm
  have hls' : Source.concat? (Source.local? I) (dFuncHeader f).locals = some ⟨_, pl⟩ := hls
  have hx : dFnTree f = Wasm.Text.L (.atom (.sym "func") ::
      (Source.idSyntax (dFuncHeader f).name ++ (dFuncHeader f).exports ++
        (dFuncHeader f).typeSyntax ++ (dFuncHeader f).locals ++ (dFuncHeader f).body)) := by
    rw [dFnTree_eq]; rfl
  have hmap : ((List.range f.nl).map (fun j => ((.num (.int f.t) : Wasm.ValType),
      some (Convert.localName (2 + j))))).map Prod.fst = List.replicate f.nl (.num (.int f.t)) := by
    simp [Function.comp_def]
  simp only [Source.func?, header_d, Option.bind_eq_bind, Option.bind_some, hnm', htu, hls',
    hOk', dite_true]
  simp only [hd', hx, dite_true, Option.bind, Option.map]
  simp [dFnDecls, hmap, dFuncHeader]

/-! ## The field dispatch and the hint pass -/

theorem inlineImport_d (I : IdCtx) (f : DFn) :
    Source.inlineImportField? I (dFnTree f) = none := by
  obtain ⟨⟨_, pn⟩, hnm, hnv⟩ := Option.map_eq_some_iff.mp (exports_k "run")
  change _ = ["run"] at hnv
  subst hnv
  have hh := header_d f
  have hnm' : Source.exports? (dFuncHeader f).exports = some ⟨["run"], pn⟩ := hnm
  rw [dFnTree_eq] at hh ⊢
  simp only [dFnHead, List.cons_append, List.nil_append] at hh ⊢
  simp only [Source.inlineImportField?, toList?_listOf, Option.bind_eq_bind, Option.bind_some,
    hh, hnm']
  simp only [dFuncHeader]
  cases hB : dToks f with
  | nil => rfl
  | cons y ys =>
    obtain ⟨a, rfl⟩ := dToks_atoms f y (by rw [hB]; simp)
    rfl

/-- **The production dispatch.** `Source.field?` tries `inlineImportField?` (which fails), then
reads the field with the plain `func?`. -/
theorem field_dFn (I : IdCtx) (ts : List (Option String)) (f : DFn)
    (hT : I.types = some "t_0" :: ts)
    (hF : functionType? I ⟨⟨0, by decide⟩⟩ =
      some ⟨[.num (.int f.t), .num (.int f.t)], [.num (.int f.t)]⟩)
    (hL : I.locals = []) (hOk : (I ++ { locals := dNames (2 + f.nl) }).Ok) :
    (Source.field? I (dFnTree f)).map Subtype.val =
      some (dFnDecls f, { funcs := [some "f_0"] }, []) := by
  obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp (func_d I ts f hT hF hL hOk)
  rw [Source.field?, inlineImport_d, Option.orElse_none, dFnTree_eq, toList?_listOf]
  rw [show dFnHead f.t ++ dLocalTrees f ++ dToks f =
    .atom (.sym "func") :: ((dFnHead f.t).tail ++ dLocalTrees f ++ dToks f) by simp [dFnHead]]
  simp only []
  rw [show (List.cons (.atom (.sym "func")) ((dFnHead f.t).tail ++ dLocalTrees f ++ dToks f)) =
    dFnHead f.t ++ dLocalTrees f ++ dToks f by simp [dFnHead], ← dFnTree_eq, hp]
  simpa using hpv

open OpTreeWaxContext in
theorem dToks_quiet (f : DFn) : ∀ x ∈ dToks f, OpTreeWaxContext.Quiet x := by
  have ht : ∀ e : OpTree, ∀ x ∈ e.srcToks f.t, OpTreeWaxContext.Quiet x := by
    intro e
    induction e with
    | param k =>
      intro x hx
      simp only [OpTree.srcToks, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact .inl ⟨_, rfl, by decide⟩
      · exact .inr ⟨_, rfl⟩
    | bin o a b iha ihb =>
      intro x hx
      simp only [OpTree.srcToks, List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | hx) | rfl
      · exact iha x hx
      · exact ihb x hx
      · exact opKeyword_quiet f.t o
  intro x hx
  simp only [dToks, wToks, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with ⟨w, -, (hx | rfl | rfl)⟩ | rfl | rfl
  · exact ht w.2 x hx
  · exact .inl ⟨_, rfl, by decide⟩
  · exact .inr ⟨_, rfl⟩
  · exact .inl ⟨_, rfl, by decide⟩
  · exact .inr ⟨_, rfl⟩

open OpTreeWaxContext in
/-- **The hint pass** names the function `$f_0` and contributes no implicit types. -/
theorem hint_dFn (R : IdCtx) (f : DFn) :
    Source.fieldHintAt R (dFnTree f) = ({ funcs := [some "f_0"] }, []) := by
  have hh := header_d f
  have hq := hints_quiet R ((dToks f).foldl (fun n x => n + syntaxNodes x + 1) 1) (dToks f)
    (dToks_quiet f)
  rw [Source.fieldHintAt]
  rw [show toList? (dFnTree f) = some (dFnHead f.t ++ dLocalTrees f ++ dToks f) by
    rw [dFnTree_eq, toList?_listOf]]
  simp only [dFnHead, List.cons_append]
  rw [hh]
  cases hB : dToks f with
  | nil => simp [Source.signatureHeader, dFuncHeader, hB, Source.syntaxTypeHints,
      Source.syntaxTypeHintsFuel]
  | cons y ys =>
    obtain ⟨a, rfl⟩ := dToks_atoms f y (by rw [hB]; simp)
    have hi : Source.headed "import" (.atom a) = false := rfl
    rw [hB] at hq
    simp only [List.foldl_cons] at hq
    simp [Source.signatureHeader, dFuncHeader, hB, Source.syntaxTypeHints, hi, hq]

/-! ## The module -/

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatModule
  (append_implicit_nil mapCertified_cons orderedAfter_of_noImport)

/-- The context the type field contributes. -/
def dTypeCtx (t : IntType) : IdCtx :=
  { types := [some "t_0"], fields := [[]], typedefs := [some (funcRec (treeFT t), 0)] }

/-- The context of both `field?` passes. -/
def dCtx (t : IntType) : IdCtx :=
  { types := [some "t_0"], fields := [[]], typedefs := [some (funcRec (treeFT t), 0)],
    funcs := [some "f_0"] }

/-- What `field?` returns for both fields of the document. -/
def dOuts (f : DFn) : List (List Decl × IdCtx × List Wasm.FuncType) :=
  [([.type (funcRec (treeFT f.t))], dTypeCtx f.t, []), (dFnDecls f, { funcs := [some "f_0"] }, [])]

theorem field_dType (I : IdCtx) (t : IntType) :
    (Source.field? I (dTypeTree t)).map Subtype.val =
      some ([.type (funcRec (treeFT t))], dTypeCtx t, []) := by
  cases t <;> rfl

theorem hint_dType (R : IdCtx) (t : IntType) :
    Source.fieldHintAt R (dTypeTree t) = (dTypeCtx t, []) := by
  cases t <;> rfl

theorem concat_dCtx (t : IntType) :
    IdCtx.concat [dTypeCtx t, { funcs := [some "f_0"] }] = dCtx t := rfl

theorem functionType_dCtx (t : IntType) :
    functionType? (dCtx t) ⟨⟨0, by decide⟩⟩ =
      some ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩ := by
  cases t <;> rfl

theorem dCtx_ok (t : IntType) : (dCtx t).Ok := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Text.Distinct, dCtx]

theorem distinct_dNames (n : Nat) : Text.Distinct (dNames n) := by
  have h : (dNames n).filterMap id = (List.range n).map Convert.localName := by
    simp [dNames, List.filterMap_map]
  unfold Text.Distinct
  rw [h]
  exact List.Nodup.map (fun _ _ h => DResolveP.localName_inj h) List.nodup_range

theorem dCtx_locals_ok (f : DFn) : (dCtx f.t ++ { locals := dNames (2 + f.nl) }).Ok := by
  have e : dCtx f.t ++ { locals := dNames (2 + f.nl) } =
      { types := [some "t_0"], fields := [[]], typedefs := [some (funcRec (treeFT f.t), 0)],
        funcs := [some "f_0"] ++ [], locals := [] ++ dNames (2 + f.nl) } := rfl
  rw [e, List.append_nil, List.nil_append]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact distinct_dNames _
    | simp [Text.Distinct]

theorem fields_d (f : DFn) :
    (Source.mapCertified (Source.field? (dCtx f.t)) [dTypeTree f.t, dFnTree f]).map
      Subtype.val = some (dOuts f) :=
  mapCertified_cons _ _ _ _ _ (field_dType _ f.t)
    (mapCertified_cons _ _ _ _ _ (field_dFn (dCtx f.t) [] f rfl (functionType_dCtx f.t) rfl
      (dCtx_locals_ok f)) rfl)

theorem provisional_d (f : DFn) (R : IdCtx) :
    IdCtx.concat (([dTypeTree f.t, dFnTree f].map (Source.fieldHintAt R)).map Prod.fst) ++
      implicitCtx (implicitTypes (IdCtx.concat (([dTypeTree f.t, dFnTree f].map
        (Source.fieldHintAt R)).map Prod.fst)).typedefs
        (([dTypeTree f.t, dFnTree f].map (Source.fieldHintAt R)).flatMap Prod.snd)) =
      dCtx f.t := by
  simp only [List.map_cons, List.map_nil, hint_dType, hint_dFn, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rw [concat_dCtx]
  exact append_implicit_nil _

theorem refined_d (f : DFn) :
    IdCtx.concat ((dOuts f).map (·.2.1)) ++
      implicitCtx (implicitTypes (IdCtx.concat ((dOuts f).map (·.2.1))).typedefs
        ((dOuts f).flatMap (·.2.2))) = dCtx f.t := by
  simp only [dOuts, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rw [concat_dCtx]
  exact append_implicit_nil _

theorem decls_d (f : DFn) :
    (dOuts f).flatMap (·.1) = .type (funcRec (treeFT f.t)) :: dFnDecls f := by
  simp [dOuts]

theorem ordered_d (f : DFn) : Source.orderedAfter false ((dOuts f).flatMap (·.1)) = true := by
  rw [decls_d]
  apply orderedAfter_of_noImport
  intro d hd
  simp only [dFnDecls, selfExports, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> rfl

theorem startCount_d (f : DFn) : startCount ((dOuts f).flatMap (·.1)) ≤ 1 := by
  rw [decls_d]
  simp [startCount, dFnDecls, selfExports]

theorem outUses_d (f : DFn) : (dOuts f).flatMap (·.2.2) = [] := rfl

theorem build_d (f : DFn) :
    build (resolve ((dOuts f).flatMap (·.1))) [] = dMod f := by
  rw [decls_d, DResolveP.dMod_eq]
  rfl

theorem moduleFields_d (f : DFn) :
    (Source.moduleFields? (dDoc f)).map Subtype.val = some [dTypeTree f.t, dFnTree f] := by
  simp only [Source.moduleFields?, dDoc, doc, toList?_listOf, Option.bind_eq_bind,
    Option.bind_some]
  simp

open OpTreeWaxModule in
theorem fields_of_eq (f : DFn) (I : IdCtx) (xs : List SExp) (hI : I = dCtx f.t)
    (hxs : xs = [dTypeTree f.t, dFnTree f]) :
    (Source.mapCertified (Source.field? I) xs).map Subtype.val = some (dOuts f) := by
  subst hI hxs
  exact fields_d f

open OpTreeWaxModule in
/-- **`module?` on the declared-local document** reads it as exactly `dMod f`. -/
theorem module_d (f : DFn) : (Source.module? (dDoc f)).map Subtype.val = some (dMod f) := by
  obtain ⟨⟨_, hf⟩, hm, hv⟩ := Option.map_eq_some_iff.mp (moduleFields_d f)
  cases hv
  simp only [Source.module?, hm, Option.bind_eq_bind, Option.bind_some]
  rw [bind_of_val (fields_of_eq f _ _ ?h1 ?f1)]
  case h1 => exact provisional_d f _
  case f1 => rfl
  rw [bind_of_val (fields_of_eq f _ _ ?h2 ?f2)]
  case h2 => exact refined_d f
  case f2 => rfl
  split
  · split
    · split
      · split
        · simp only [Option.map_some, outUses_d]
          exact congrArg some (build_d f)
        · exact absurd (startCount_d f) ‹_›
      · exact absurd (ordered_d f) ‹_›
    · exact absurd (refined_d f ▸ dCtx_ok f.t) ‹_›
  · exact absurd rfl ‹_›

/-- The canonical parser rejects the document: it needs exactly one top-level `(module …)`. -/
theorem parseCanonical_d (p : CanonicalPolicy) (f : DFn) :
    parseCanonicalWith? p (dDoc f) = none := by
  unfold parseCanonicalWith? parseModule?
  rw [dDoc, doc, toList?_listOf]
  rfl

theorem parseSupported_d (f : DFn) : parseSupported? (dDoc f) = some (dMod f) := by
  unfold parseSupported?
  rw [parseCanonical_d]
  simpa using module_d f

/-- **The whole read-back**: production `CoreWat.textCore` reads whatever text Wax's native
printer returns on `dLowered f` as exactly `dMod f`. -/
theorem textCore_renderModule_dLowered (f : DFn) {s : String}
    (hs : Wat.renderModule .plain (dLowered f) = .ok s) :
    CoreWat.textCore s = some (dMod f) := by
  rw [CoreWat.textCore, DWatLex.sexpWatFullExec_renderModule_dLowered f hs, Option.bind_some]
  exact parseSupported_d f

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DWatModule
