module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeWat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteWatLines.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeWat
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteWatLines
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteWatParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNestWatModule
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNestPreLayout

@[expose] public section

/-! # Proofs: the explicit `if` model, printed by Wax and read back -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteTopWat

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding Silmaril.Wasm.Text.Core
open Silmaril.Formats.SExpEncoding.Wat Silmaril.Formats.SExpEncoding.Wat.Render

/-! ## Pre-layout: a value `if` over `NestFixed` branches -/

theorem preorder_valIf (t : IntType) (th el : List TInstr) :
    preorderList [valIf t th el] = valIf t th el :: (preorderList th ++ preorderList el) := by
  simp [preorderList, Instr.preorder]

theorem nestFixed_valIf (t : IntType) {th el : List TInstr} (ha : NestFixed th)
    (hb : NestFixed el) : NestFixed [valIf t th el] where
  sugar := by simp [SugarExpand.instrs, SugarExpand.instr, ha.sugar, hb.sugar]
  check := by
    simp only [SugarExpand.checkInstrs, SugarExpand.checkInstr, ha.check, hb.check, bind,
      Except.bind]
    rfl
  aliases := fun ds => by
    simp only [Aliases.instrs, Aliases.instr, Option.mapM_some,
      NestPreLayout.blockType_aliases, ha.aliases ds, hb.aliases ds, bind, Except.bind, pure,
      Except.pure, Functor.map, Except.map]
  refFree := by
    have h1 := ha.refFree
    have h2 := hb.refFree
    simp only [Resolve.refFuncs] at h1 h2 ⊢
    rw [preorder_valIf, List.filterMap_cons, List.filterMap_append, h1, h2]
    rfl
  ifFree := fun id tu ls ex p => by
    have h1 := ha.ifFree id tu ls ex p
    have h2 := hb.ifFree id tu ls ex p
    simp only [Wat.hasIfAnnotation] at h1 h2 ⊢
    rw [preorder_valIf, List.any_cons, List.any_append, h1, h2]
    rfl

theorem nestFixed_iteTop (t : IntType) (c a b : BTree) : NestFixed (iteTopTcode t c a b) :=
  nestFixed_append (nestFixed_bt t c) (nestFixed_valIf t (nestFixed_bt t a) (nestFixed_bt t b))

/-! ## Lines -/

theorem instrsLines_append (d : Nat) : ∀ (xs ys : List TInstr) (lx ly : List Wat.Line),
    Wat.instrsLines d xs = .ok lx → Wat.instrsLines d ys = .ok ly →
      Wat.instrsLines d (xs ++ ys) = .ok (lx ++ ly)
  | [], ys, lx, ly, hx, hy => by
    simp only [Wat.instrsLines, pure, Except.pure] at hx
    cases hx; simpa using hy
  | x :: xs, ys, lx, ly, hx, hy => by
    rw [Wat.instrsLines] at hx
    cases hl : Wat.instrLines d x with
    | error e => simp [hl, bind, Except.bind] at hx
    | ok l =>
      cases hr : Wat.instrsLines d xs with
      | error e => simp [hl, hr, bind, Except.bind] at hx
      | ok r =>
        simp only [hl, hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hx
        subst hx
        rw [List.cons_append, Wat.instrsLines, hl, instrsLines_append d xs ys r ly hr hy]
        simp [bind, Except.bind, pure, Except.pure]

/-- The `if`'s tokens. -/
abbrev ifToks (t : IntType) (a b : BTree) : List SExp :=
  .atom (.sym "if") :: listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] ::
    (btToks t a ++ .atom (.sym "else") :: (btToks t b ++ [.atom (.sym "end")]))

theorem layout_iteTop (t : IntType) (c a b : BTree) (hc : c.blockDepth ≤ 29)
    (ha : a.blockDepth ≤ 28) (hb : b.blockDepth ≤ 28) :
    ∃ lc li, NestList straightWords 1 (btTcode t c) lc (btToks t c) ∧
      IteAt straightWords 1 (valIf t (btTcode t a) (btTcode t b)) li (ifToks t a b) := by
  obtain ⟨lc, hlc⟩ := nestList_bt t c 1 (by omega)
  obtain ⟨la, hla⟩ := nestList_bt t a 2 (by omega)
  obtain ⟨lb, hlb⟩ := nestList_bt t b 2 (by omega)
  exact ⟨lc, _, hlc, .withElse t (by decide) hla hlb (BTreeWat.btTcode_ne t b)⟩

theorem renderInstrs_iteTop {t : IntType} {c a b : BTree} {lc li : List Wat.Line}
    (hlc : NestList straightWords 1 (btTcode t c) lc (btToks t c))
    (hli : IteAt straightWords 1 (valIf t (btTcode t a) (btTcode t b)) li (ifToks t a b)) :
    Wat.renderInstrs (iteTopTcode t c a b) 1 =
      .ok (String.join ((lc ++ li).map fun l => l.render ++ "\n")) := by
  have h1 := instrsLines_nest hlc
  have h2 : Wat.instrsLines 1 [valIf t (btTcode t a) (btTcode t b)] = .ok (li ++ []) := by
    simp [Wat.instrsLines, instrLines_iteAt hli, bind, Except.bind, pure, Except.pure]
  have := instrsLines_append 1 _ _ _ _ h1 h2
  simp only [List.append_nil] at this
  simp only [Wat.renderInstrs, iteTopTcode, this, bind, Except.bind, pure, Except.pure]

/-! ## Lexing and bracketing the module text -/

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex in
theorem sexpWatExec_oneFuncText_pieces (t : IntType) {ls : List Wat.Line} {T : List SExp}
    (hlp : NestWatLex.LinesPieces ls T) (hp : ∀ x ∈ T, OpTreeWaxLex.Proper x) :
    sexpWatExec? .core3 (oneFuncText t (String.join (ls.map fun l => l.render ++ "\n"))) =
      some (oneFuncWaxTree t T) := by
  set s := String.join (ls.map fun l => l.render ++ "\n")
  obtain ⟨ps, hc, hw, hk, _⟩ := hlp
  have hc' : s.toList = charsOf ps := by
    rw [toList_join_map (fun l : Wat.Line => l.render ++ "\n"), ← hc]; rfl
  have hb : ∀ m ≥ 3 + s.length, lexGo .core3 m (s.toList ++ [')', '\n']) =
      some (elemToks T ++ [.rp]) := by
    intro m hm
    rw [hc', ← hk]
    exact lex_pieces ps hw _ _ 3 OneFuncText.lex_close m
      (by rw [← hc', String.length_toList]; omega)
  unfold sexpWatExec? lexExec?
  have hlen : (oneFuncText t s).toList.length = (headerText t).length + s.length + 2 := by
    simp [oneFuncText, String.length_toList]; omega
  have hl : ∀ m ≥ 3 + s.length + (headerText t).length, lexGo .core3 m (oneFuncText t s).toList =
      some (headerToks t ++ (elemToks T ++ [.rp])) := by
    intro m hm
    have := OneFuncLex.lex_headerText t _ _ (3 + s.length) hb m hm
    simpa [oneFuncText, String.toList_append, List.append_assoc] using this
  rw [hl ((oneFuncText t s).toList.length + 1) (by omega), OneFuncLex.doc_toks]
  simp only [Option.bind_some, bracketExec?, treesExec?]
  have hp' : ∀ x ∈ [waxTypeTree t, listOf (waxFuncHead t ++ T)], OpTreeWaxLex.Proper x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact proper_typeTree t
    · refine .list ?_
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact proper_head t x hx
      · exact hp x hx
  have hgo : ∀ m ≥ 1, treesGo m [] = some ([], []) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have := brackets_elems _ (fun x hx => brackets (hp' x hx)) [] [] [] 1 hgo
    ((elemToks [waxTypeTree t, listOf (waxFuncHead t ++ T)]).length + 1) (by omega)
  simp only [List.append_nil] at this
  rw [this]
  rfl

/-! ## No signature hints -/

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext (Quiet opKeyword_quiet)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NestWatModule (quiet_result hints_result)

/-- Token runs with no signature hint: quiet tokens, `(result T)` lists, and `block` or `if`
followed by `(result T)` and an atom. -/
inductive HintFreeI : List SExp → Prop where
  | nil : HintFreeI []
  | tok {x : SExp} {xs : List SExp} (hq : Quiet x) (h : HintFreeI xs) : HintFreeI (x :: xs)
  | res (t : IntType) {xs : List SExp} (h : HintFreeI xs) :
      HintFreeI (listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] :: xs)
  | ctl (kw : String) (hkw : kw = "block" ∨ kw = "if") (t : IntType) {a : Atom}
      {r : List SExp}
      (h : HintFreeI (listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] :: .atom a :: r)) :
      HintFreeI (.atom (.sym kw) ::
        listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] :: .atom a :: r)

theorem header_kw (kw : String) (hkw : kw = "block" ∨ kw = "if") (t : IntType) (a : Atom)
    (r : List SExp) :
    Source.header? kw (listOf (.atom (.sym kw) :: BlockWatParse.resultTree t :: .atom a :: r)) =
      some (BlockWatParse.blockHeader t (.atom a :: r)) := by
  rcases hkw with rfl | rfl
  · exact BlockWatParse.header_block t _ (by simp)
  · exact IteWatParse.header_if t _ (by simp)

theorem hints_hintFreeI (R : IdCtx) :
    ∀ (f : Nat) (xs : List SExp), HintFreeI xs → Source.syntaxTypeHintsFuel f R xs = []
  | 0, _, _ => by simp [Source.syntaxTypeHintsFuel]
  | _ + 1, [], _ => by simp [Source.syntaxTypeHintsFuel]
  | f + 1, x :: xs, h => by
    cases h with
    | tok hq h =>
      have ih := hints_hintFreeI R f xs h
      rcases hq with ⟨s, rfl, h1, h2, h3, h4, h5, h6⟩ | ⟨n, rfl⟩
      · simp [Source.syntaxTypeHintsFuel, ih, toList?, h1, h2, h3, h4, h5, h6]
      · simp [Source.syntaxTypeHintsFuel, ih, toList?]
    | res t h =>
      have ih := hints_hintFreeI R f xs h
      simp [-listOf_cons, Source.syntaxTypeHintsFuel, ih, toList?_listOf, hints_result]
    | @ctl kw hkw t a r h =>
      have ih := hints_hintFreeI R f _ h
      have hh := header_kw kw hkw t a r
      obtain ⟨⟨rs, prs⟩, hr, hv⟩ := Option.map_eq_some_iff.mp (BlockWatParse.results_block R t)
      change rs = _ at hv
      subst hv
      have hps : Source.concat? (Source.param? R)
          (BlockWatParse.blockHeader t (.atom a :: r)).params =
            some ⟨[], ⟨[], .nil, rfl, by decide⟩⟩ := rfl
      have hrs : Source.concat? (Source.result? R)
          (BlockWatParse.blockHeader t (.atom a :: r)).results = some ⟨_, prs⟩ := hr
      simp only [listOf, List.foldr_cons, List.foldr_nil] at ih ⊢
      simp only [Source.syntaxTypeHintsFuel, ih, toList?]
      have hh' : Source.header? kw (Formats.SExp2.cons (Silmaril.Wasm.Text.K kw)
          (((Formats.SExp2.atom (Atom.sym "result")).cons
            ((Formats.SExp2.atom (Atom.sym (typeWord t))).cons Formats.SExp2.nil)).cons
            ((Formats.SExp2.atom a).cons (listOf r)))) =
          some (BlockWatParse.blockHeader t (.atom a :: r)) := hh
      rcases hkw with rfl | rfl <;>
      · simp
        rw [hh']
        simp only [hps, hrs]
        simp [BlockWatParse.blockHeader]

theorem hintFreeI_append {a b : List SExp} (ha : HintFreeI a) (hb : HintFreeI b) :
    HintFreeI (a ++ b) := by
  induction ha with
  | nil => simpa using hb
  | tok hq _ ih => exact .tok hq ih
  | res t _ ih => exact .res t ih
  | ctl kw hkw t _ ih => exact .ctl kw hkw t ih

theorem quiet_kw (s : String) (h1 : s ≠ "call_indirect") (h2 : s ≠ "return_call_indirect")
    (h3 : s ≠ "block") (h4 : s ≠ "loop") (h5 : s ≠ "if") (h6 : s ≠ "try_table") :
    Quiet (.atom (.sym s)) := .inl ⟨s, rfl, h1, h2, h3, h4, h5, h6⟩

theorem ctl_tail {kw : String} (hkw : kw = "block" ∨ kw = "if") (t : IntType) {xs : List SExp}
    (hx : HintFreeI xs) (hh : ∃ s tl, xs = .atom (.sym s) :: tl) :
    HintFreeI (.atom (.sym kw) ::
      listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] :: xs) := by
  obtain ⟨s, tl, rfl⟩ := hh
  exact .ctl kw hkw t (.res t hx)

theorem hintFreeI_bt (t : IntType) : ∀ e : BTree, HintFreeI (btToks t e)
  | .local _ => .tok (quiet_kw _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)) (.tok (.inr ⟨_, rfl⟩) .nil)
  | .bin o a b =>
    hintFreeI_append (hintFreeI_append (hintFreeI_bt t a) (hintFreeI_bt t b))
      (.tok (opKeyword_quiet t o) .nil)
  | .blk e => by
    obtain ⟨s, tl, he⟩ := BTreeWat.btToks_head t e
    exact ctl_tail (Or.inl rfl) t
      (hintFreeI_append (hintFreeI_bt t e) (.tok (quiet_kw _ (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)) .nil))
      ⟨s, tl ++ [.atom (.sym "end")], by simp [he]⟩

theorem hintFreeI_iteTop (t : IntType) (c a b : BTree) : HintFreeI (iteTopToks t c a b) := by
  obtain ⟨s, tl, ha⟩ := BTreeWat.btToks_head t a
  have hend : HintFreeI [.atom (.sym "end")] := .tok (quiet_kw _ (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)) .nil
  have helse : Quiet (.atom (.sym "else")) := quiet_kw _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  refine hintFreeI_append (hintFreeI_bt t c) (ctl_tail (Or.inr rfl) t
    (hintFreeI_append (hintFreeI_bt t a) (.tok helse (hintFreeI_append (hintFreeI_bt t b) hend)))
    ⟨s, tl ++ .atom (.sym "else") :: (btToks t b ++ [.atom (.sym "end")]), by simp [ha]⟩)

theorem syntaxTypeHints_iteTop (t : IntType) (c a b : BTree) (R : IdCtx) :
    Source.syntaxTypeHints R (iteTopToks t c a b) = [] :=
  hints_hintFreeI R _ _ (hintFreeI_iteTop t c a b)

/-! ## The body read -/

theorem branch_read (t : IntType) (e : BTree) (J : IdCtx)
    (h : J.locals = [some "x_0", some "x_1"]) (g : Nat) (hg : (btToks t e).length + 1 ≤ g) :
    (Source.exprFuel? g J (btToks t e)).map Subtype.val = some ((e.toE t).code) := by
  have hl := BTreeWat.code_length t e
  have := BTreeWat.btcursor t e J h g [] (by simp) (by omega)
  rw [List.append_nil] at this
  rw [this]
  obtain ⟨g', hg'⟩ : ∃ g', g - ((e.toE t).code).length = g' + 1 :=
    ⟨g - ((e.toE t).code).length - 1, by omega⟩
  rw [hg', BTreeWat.exprFuel_nil]
  simp

theorem expr_iteTop (t : IntType) (c a b : BTree) (J : IdCtx)
    (h : J.locals = [some "x_0", some "x_1"]) :
    (Source.expr? J (iteTopToks t c a b)).map Subtype.val = some (iteTopCode t c a b) := by
  unfold Source.expr?
  set F := (iteTopToks t c a b).foldl (fun n x => n + syntaxNodes x + 1) 1
  have hF := OpTreeSourceParse.foldl_ge (iteTopToks t c a b) 1
  have hlc := BTreeWat.code_length t c
  have hlen : (iteTopToks t c a b).length =
      (btToks t c).length + (btToks t a).length + (btToks t b).length + 4 := by
    simp [iteTopToks]; omega
  have hrest : ∀ n tail, ifToks t a b ≠ .atom (.id n) :: tail := by intro n tail; simp
  have h1 := BTreeWat.btcursor t c J h F (ifToks t a b) hrest (by omega)
  rw [show iteTopToks t c a b = btToks t c ++ ifToks t a b from rfl, h1]
  obtain ⟨g, hg⟩ : ∃ g, F - ((c.toE t).code).length = g + 2 :=
    ⟨F - ((c.toE t).code).length - 2, by omega⟩
  have hJ : ({ J with labels := none :: J.labels } : IdCtx).locals = [some "x_0", some "x_1"] := h
  have hca := branch_read t a { J with labels := none :: J.labels } hJ g (by omega)
  have hcb := branch_read t b { J with labels := none :: J.labels } hJ g (by omega)
  have hb0 : ∀ n, (btToks t b).head? ≠ some (.atom (.id n)) := by
    obtain ⟨s, tl, hb⟩ := BTreeWat.btToks_head t b
    intro n; simp [hb]
  have ha0 : ∀ x ∈ (btToks t a).head?, ∃ y, x = .atom y := by
    obtain ⟨s, tl, ha⟩ := BTreeWat.btToks_head t a
    simp [ha]
  have h2 := IteWatParse.exprFuel_ifElse J t _ _ [] g (BTreeWat.balanced_bt t a) ha0
    (BTreeWat.balanced_bt t b) hb0 (by simp) hca hcb
  rw [List.append_nil] at h2
  rw [hg, OpTreeWaxFunc.pmap_prefix, h2, BTreeWat.exprFuel_nil]
  simp [iteTopCode]

/-! ## The read-back -/

theorem iteTop_head (t : IntType) (c a b : BTree) : ∃ x r, iteTopToks t c a b = .atom x :: r := by
  obtain ⟨s, tl, hc⟩ := BTreeWat.btToks_head t c
  exact ⟨.sym s, tl ++ ifToks t a b, by simp [iteTopToks, hc]⟩

theorem textCore_renderModule_iteTop (t : IntType) (c a b : BTree) (hc : c.blockDepth ≤ 29)
    (ha : a.blockDepth ≤ 28) (hb : b.blockDepth ≤ 28) :
    ∃ txt, Wat.renderModule .plain (oneFuncLowered t (iteTopTcode t c a b)) = .ok txt ∧
      CoreWat.textCore txt = some (treeMod t (iteTopCode t c a b)) := by
  obtain ⟨lc, li, hlc, hli⟩ := layout_iteTop t c a b hc ha hb
  have hne : iteTopTcode t c a b ≠ [] := by simp [iteTopTcode]
  rw [renderModule_oneFunc_nest t (nestFixed_iteTop t c a b) hne, renderInstrs_iteTop hlc hli]
  refine ⟨_, rfl, ?_⟩
  have hlp : NestWatLex.LinesPieces (lc ++ li) (iteTopToks t c a b) :=
    NestWatLex.linesPieces_append (NestWatLex.linesPieces_nestList hlc)
      (IteWatLines.linesPieces_iteAt hli)
  have hp : ∀ x ∈ iteTopToks t c a b, OpTreeWaxLex.Proper x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact NestWatLex.proper_nestList hlc x hx
    · exact IteWatLines.proper_iteAt hli x hx
  have hx := sexpWatFullExec?_of_bytes
    (sexpWatByteExec?_of_original (sexpWatExec_oneFuncText_pieces t hlp hp))
  rw [CoreWat.textCore, hx, Option.bind_some]
  exact parseSupported_oneFuncWaxTree_of_hints t _ _ (iteTop_head t c a b)
    (syntaxTypeHints_iteTop t c a b) (fun J h => expr_iteTop t c a b J h)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteTopWat
