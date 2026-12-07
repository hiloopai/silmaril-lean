module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBodyModuleParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeModuleParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamArgListParse
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: the two-parameter `run` module around a general statement run

* `frun_moduleField_bound`: the export attribute, `fn f_0: t_0(x_0: T, x_1: T) -> T {`, a whole
  `StmtSeq`, and `}`.
* `parseTokens_boundBody`: the whole module, up to locations.
* `parseTokens_boundCalls`: any list of call statements as the body, for example recursive calls
  `f_0(x_0, x_1);` over the bound parameters.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundBodyParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BodyModuleParse

/-- A parsed two-parameter function field `f` of type `tn`, exported as the bytes `bs`, with body
`es`, located anywhere. -/
def FnBoundAtT (bs : List UInt8) (f tn : String) (T : SType) (es : List (Instr Loc))
    (lf : Located (ModuleField Loc)) : Prop :=
  ∃ l₁ l₂ l₃ l₄ ft sp,
    lf = ⟨.func ⟨f, l₁⟩ (some ⟨tn, l₂⟩) (some ft) (none, es) [exportAttr bs l₃ l₄], sp⟩ ∧
    ft.params.map pview = (twoParams T).map SParam.view ∧ ft.results = [T.full]

theorem frun_moduleField_boundT {ts : Array LToken} {i n j : Nat} {bs : List UInt8}
    {f tn : String} {T : SType} {es : List (Instr Loc)} {r₀ r : List Token}
    (h : (KL ts).drop i = attrKinds bs ++ .fn :: .ident f :: (hdTailT tn T ++ .lbrace :: r₀))
    (hs : StmtSeq ts (n + 2) (i + 22) es j) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ lf, frun (moduleField ts (n + 5)) i = .ok (.plain lf, j + 1) ∧
      FnBoundAtT bs f tn T es lf := by
  have h0 : (KL ts).drop i = .sharp :: .lbracket :: .ident "export" :: (.equal ::
      .string bs :: .rbracket :: .fn :: (.ident f ::
      (hdTailT tn T ++ .lbrace :: r₀))) := by rw [h]; rfl
  obtain ⟨s, hs0⟩ := frun_startPos ts i
  obtain ⟨lt2, hpk2, htok2⟩ := frun_tokAt (k := 2) h0 rfl
  obtain ⟨l₃, l₄, hal⟩ := frun_attrList_one (n := n) h
  have hd : (KL ts).drop (i + 6) = .fn :: .ident f ::
      (hdTailT tn T ++ .lbrace :: r₀) := by
    have := fdrop_add (l := attrKinds bs) h
    simp only [attrKinds, List.length_cons, List.length_nil] at this
    rw [this]
  have h1 : (KL ts).drop (i + 6 + 1) = .ident f :: .colon :: .ident tn ::
      (.lparen :: (paramsToks (twoParams T) ++ .rparen :: (resToks (some T) ++ .lbrace :: r₀))) := by
    rw [fdrop_succ hd]; simp [hdTailT]
  obtain ⟨ds, hds⟩ := frun_startPos ts (i + 6)
  obtain ⟨l₁, l₂, ft, hfd, hp, hrr⟩ := frun_funDecl_namedT (s := ds) h1
  have hb : (KL ts).drop (i + 6 + 1 + 3 + 11) = .lbrace :: r₀ := by
    have := fdrop_add (l := .ident f :: hdTailT tn T) (r := .lbrace :: r₀)
      (by rw [fdrop_succ hd]; simp)
    rw [← this]; congr 1
  obtain ⟨sp, hdef⟩ := frun_definition_body (n := n + 2) (s := s)
    (attrs := [exportAttr bs l₃ l₄]) hd hds hfd hb hs hr
  refine ⟨_, ?_, l₁, l₂, l₃, l₄, ft, sp, rfl, hp, hrr⟩
  have hal' : frun (attrList ts (n + 4)) i = _ := hal
  have hdef' : frun (definition ts (n + 4) s [exportAttr bs l₃ l₄]) (i + 6) = _ := hdef
  simp only [moduleField, frun_bind, hs0, frun_peek h0, frun_peek2 h0, hpk2, htok2, hal', hdef',
    frun_pure]

/-- A parsed two-parameter function field with body `es`, located anywhere. -/
def FnBoundAt (T : SType) (es : List (Instr Loc)) (lf : Located (ModuleField Loc)) : Prop :=
  FnBoundAtT "run".toUTF8.toList (Convert.funcName 0) "t_0" T es lf

theorem frun_moduleField_bound {ts : Array LToken} {i n j : Nat} {T : SType}
    {es : List (Instr Loc)} {r₀ r : List Token}
    (h : (KL ts).drop i = attrKinds "run".toUTF8.toList ++ .fn :: .ident (Convert.funcName 0) ::
      (hdTail T ++ .lbrace :: r₀))
    (hs : StmtSeq ts (n + 2) (i + 22) es j) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ lf, frun (moduleField ts (n + 5)) i = .ok (.plain lf, j + 1) ∧ FnBoundAt T es lf :=
  frun_moduleField_boundT h hs hr

theorem boundModKinds_eq (t : Silmaril.Wasm.IntType) (body : List Token) :
    boundModKinds t body = typeTreeKinds (sty t) ++ (attrKinds "run".toUTF8.toList ++
      .fn :: .ident (Convert.funcName 0) :: (hdTail (sty t) ++ .lbrace ::
        (body ++ [.rbrace, .eof]))) := by
  simp [boundModKinds, boundPrefixKinds, typeTreeKinds, attrKinds, hdTail, paramsToks, twoParams,
    SParam.toks, resToks, sty_name]

theorem parseTokens_bound {ts : Array LToken} {t : Silmaril.Wasm.IntType} {body : List Token}
    {es : List (Instr Loc)} (hs : StmtSeq ts (64 * ts.size + 60) 34 es (34 + body.length))
    (h : KL ts = boundModKinds t body) :
    ∃ TF FF, parseTokens ts = .ok [TF, FF] ∧
      (∃ l₀ l₁ l₂ sp, TF = ⟨.type_ [⟨(⟨"t_0", l₀⟩, funcSub ⟨[⟨(none, (sty t).full), l₁⟩,
        ⟨(none, (sty t).full), l₂⟩], [(sty t).full]⟩), sp⟩], sp⟩) ∧ FnBoundAt (sty t) es FF := by
  rw [boundModKinds_eq] at h
  have h0 : (KL ts).drop 0 = typeTreeKinds (sty t) ++ (attrKinds "run".toUTF8.toList ++
      .fn :: .ident (Convert.funcName 0) :: (hdTail (sty t) ++ .lbrace ::
        (body ++ [.rbrace, .eof]))) := by simp [h]
  have h0' : (KL ts).drop 0 = .type_ :: ((typeTreeKinds (sty t)).tail ++
      (attrKinds "run".toUTF8.toList ++ .fn :: .ident (Convert.funcName 0) ::
        (hdTail (sty t) ++ .lbrace :: (body ++ [.rbrace, .eof])))) := by rw [h0]; rfl
  have hsz : 2 ≤ ts.size := by
    have h1 := congrArg List.length h
    simp only [KL, List.length_map, Array.length_toList, List.length_append, typeTreeKinds,
      List.length_cons, List.length_nil] at h1
    omega
  obtain ⟨TF, htf, hTF⟩ : ∃ TF, frun (moduleField ts (64 * ts.size + 62 + 1)) 0 =
      .ok (.plain TF, 0 + 12) ∧ ∃ l₀ l₁ l₂ sp, TF = ⟨.type_ [⟨(⟨"t_0", l₀⟩,
        funcSub ⟨[⟨(none, (sty t).full), l₁⟩, ⟨(none, (sty t).full), l₂⟩], [(sty t).full]⟩), sp⟩],
        sp⟩ := by
    obtain ⟨l₀, l₁, l₂, sp, htf⟩ := frun_moduleField_typeTree (k := 64 * ts.size + 62) h0
    exact ⟨_, htf, l₀, l₁, l₂, sp, rfl⟩
  have h12 : (KL ts).drop (0 + 12) = attrKinds "run".toUTF8.toList ++ .fn ::
      .ident (Convert.funcName 0) :: (hdTail (sty t) ++ .lbrace :: (body ++ [.rbrace, .eof])) :=
    fdrop_add (l := typeTreeKinds _) h0
  have h12' : (KL ts).drop (0 + 12) = .sharp :: ((attrKinds "run".toUTF8.toList).tail ++ .fn ::
      .ident (Convert.funcName 0) :: (hdTail (sty t) ++ .lbrace :: (body ++ [.rbrace, .eof]))) := by
    rw [h12]; rfl
  have hj : (KL ts).drop (34 + body.length) = [.rbrace, .eof] := by
    have := fdrop_add (l := attrKinds "run".toUTF8.toList ++ .fn :: .ident (Convert.funcName 0) ::
      (hdTail (sty t) ++ .lbrace :: body)) (r := [.rbrace, .eof]) (by rw [h12]; simp)
    have e : 0 + 12 + (attrKinds "run".toUTF8.toList ++ .fn :: .ident (Convert.funcName 0) ::
        (hdTail (sty t) ++ .lbrace :: body)).length = 34 + body.length := by
      simp only [attrKinds, List.length_append, List.length_cons, List.length_nil, hdTail_length]
      omega
    rwa [e] at this
  obtain ⟨FF, hff, hFF⟩ := frun_moduleField_bound (n := 64 * ts.size + 58) (by simpa using h12)
    hs hj
  have hE : (KL ts).drop (34 + body.length + 1) = [.eof] := fdrop_succ hj
  obtain ⟨_, he⟩ := frun_expect (w := "a module field or the end of the file") hE
  refine ⟨TF, FF, ?_, hTF, hFF⟩
  obtain ⟨M, hM⟩ : ∃ M, ts.size = M + 1 + 1 := ⟨ts.size - 2, by omega⟩
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  have hfl64 : 64 * (ts.size + 1) = 64 * ts.size + 62 + 1 + 1 := by omega
  have hff' : frun (moduleField ts (64 * ts.size + 62 + 1)) (0 + 12) = _ := hff
  have hrun : frun (parseModule ts) 0 = .ok ([TF, FF], 34 + body.length + 1 + 1) := by
    simp only [parseModule, frun_bind, hfl64, fieldList_eq, Std.Legacy.Range.forIn_eq_forIn_range',
      hrs]
    rw [show ts.size + 1 = M + 1 + 1 + 1 by omega]
    simp only [List.range'_succ, frun_forIn_cons, flBody, frun_bind, frun_peek h0',
      show (Token.type_ == Token.semi) = false by decide, Bool.false_eq_true, ↓reduceIte,
      show startsField? Token.type_ = true by decide, htf, frun_pure, frun_peek h12',
      show (Token.sharp == Token.semi) = false by decide,
      show startsField? Token.sharp = true by decide, hff', frun_peek hE,
      show (Token.eof == Token.semi) = false by decide, show startsField? Token.eof = false by decide]
    have hl : lowerFields ((#[].push (RawField.plain TF)).push (RawField.plain FF)).toList =
        .ok [TF, FF] := by
      have := lowerFields_go_plain [TF, FF] []
      simpa [lowerFields] using this
    simp only [hl, liftE, frun_pure, he]
  show (parseModule ts).run' 0 = _
  have : (parseModule ts).run' 0 = (frun (parseModule ts) 0).map Prod.fst := rfl
  rw [this, hrun]; rfl

/-- **The two-parameter module with a statement body parses back, up to locations.** -/
theorem parseTokens_boundBody {ts : Array LToken} {t : Silmaril.Wasm.IntType} {body : List Token}
    {ws : List (Instr Loc)} {d : Nat} (hs : BoundStmtsFrom ts body ws d) (hd : d ≤ 64 * ts.size + 60)
    (h : ts.toList.map (·.tok) = boundModKinds t body) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = boundModuleAst t ws := by
  have hsz : 2 ≤ ts.size := by
    have h1 := congrArg List.length h
    simp only [List.length_map, Array.length_toList, boundModKinds, boundPrefixKinds,
      List.length_append, List.length_cons, List.length_nil] at h1
    omega
  obtain ⟨es, hes, hw⟩ := hs (64 * ts.size + 60) (by omega)
  obtain ⟨TF, FF, hp, ⟨l₀, l₁, l₂, sp, rfl⟩, ⟨m₁, m₂, m₃, m₄, ft, sp', rfl, hpv, hr⟩⟩ :=
    parseTokens_bound hes h
  refine ⟨_, hp, ?_⟩
  simp only [relocModule, relocLocatedFields, relocLocatedField, relocField, Option.map_some,
    reloc_ft hpv hr]
  simp only [relocRecType, List.map_cons, List.map_nil, relocSubType, funcSub, relocCompType,
    relocFuncType, relocInstrs_eq_map, hw, boundModuleAst]
  rw [typeName_zero]
  cases t <;> rfl

/-- Call statements before `}` at the body cursor, at every statement fuel from `7`. -/
theorem boundStmts_calls {ts : Array LToken} {t : Silmaril.Wasm.IntType} (cs : List CallSpec)
    (h : ts.toList.map (·.tok) = boundModKinds t (callStmtKinds cs)) :
    BoundStmtsFrom ts (callStmtKinds cs) (cs.map callWax) 7 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have h34 : (KL ts).drop 34 = callStmtKinds cs ++ .rbrace :: [.eof] := by
    have h' : KL ts = boundPrefixKinds t ++ (callStmtKinds cs ++ [.rbrace, .eof]) := by
      simpa [KL, boundModKinds] using h
    rw [h']
    simp [boundPrefixKinds]
  exact stmtSeq_calls cs 34 _ h34

/-- `let x_2: T = e; return x_2;` before `}` is a `StmtSeq` at every statement fuel from
`16 * e.size + 17`, for any operator tree `e`. -/
theorem boundStmts_letRet {ts : Array LToken} {t : Silmaril.Wasm.IntType} (e : OpTree)
    (h : ts.toList.map (·.tok) = boundModKinds t (letRetKinds t e)) :
    BoundStmtsFrom ts (letRetKinds t e) (letRetWax t e) (16 * e.size + 17) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 * e.size + 17 := ⟨n - (16 * e.size + 17), by omega⟩
  have h34 : (KL ts).drop 34 = .let_ :: .ident (Convert.localName 2) :: .colon ::
      .ident (sty t).name :: .equal :: (e.kinds 0 ++ .semi :: .return_ ::
        .ident (Convert.localName 2) :: .semi :: .rbrace :: [.eof]) := by
    have h' : KL ts = boundPrefixKinds t ++ (letRetKinds t e ++ [.rbrace, .eof]) := by
      simpa [KL, boundModKinds] using h
    rw [h', sty_name]
    simp [boundPrefixKinds, letRetKinds]
  have h39 : (KL ts).drop (34 + 5) = e.kinds 0 ++ .semi :: (.return_ ::
      .ident (Convert.localName 2) :: .semi :: .rbrace :: [.eof]) := by
    have := fdrop_add (l := [.let_, .ident (Convert.localName 2), .colon, .ident (sty t).name,
      .equal]) (r := e.kinds 0 ++ .semi :: .return_ :: .ident (Convert.localName 2) :: .semi ::
        .rbrace :: [.eof]) (by rw [h34]; rfl)
    simpa using this
  obtain ⟨x, k, he, hw, _⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeParse.frun_expr_tree e.size e (le_refl _) m 0 .semi _ (34 + 5) h39
    (Or.inl (by simp))
  obtain ⟨l₁, l₁', hst1⟩ := StmtListParse.statement_let_typed (n := m + 16 * e.size + 16) h34 he
  have hq1 : (KL ts).drop (34 + 5 + (e.kinds 0).length) = .semi :: (.return_ ::
      .ident (Convert.localName 2) :: .semi :: .rbrace :: [.eof]) := fdrop_add h39
  have hr : (KL ts).drop (34 + 5 + (e.kinds 0).length + 1) = .return_ ::
      .ident (Convert.localName 2) :: .semi :: .rbrace :: [.eof] := fdrop_succ hq1
  obtain ⟨lx, hx⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.ArgListParse.frun_expr_ident
    (m := m + 16 * e.size + 14) (mp := 0) (fdrop_succ hr) ⟨by simp, by simp, by simp⟩
    (Or.inl (by simp))
  obtain ⟨l₂, hst2⟩ := StmtListParse.statement_return (n := m + 16 * e.size + 16) hr rfl hx
  have hq2 : (KL ts).drop (34 + 5 + (e.kinds 0).length + 1 + 1 + 1) = .semi :: .rbrace :: [.eof] :=
    fdrop_succ (fdrop_succ hr)
  have hend : 34 + 5 + (e.kinds 0).length + 1 + 1 + 1 + 1 = 34 + (letRetKinds t e).length := by
    simp [letRetKinds]; omega
  refine ⟨[mkI (.let_ [(some ⟨Convert.localName 2, l₁⟩, some (sty t).full)] (some x)) l₁',
    mkI (.return_ (some (mkI (.get ⟨Convert.localName 2, lx⟩) lx))) l₂], ?_, ?_⟩
  · refine StmtListParse.stmtSeq_cons h34 StmtListParse.stmtHead_let (by omega) hst1 hq1 ?_
    refine StmtListParse.stmtSeq_cons hr StmtListParse.stmtHead_return (by omega) hst2 hq2 ?_
    rw [hend]
    exact StmtListParse.stmtSeq_nil
  · simp only [List.map_cons, List.map_nil, letRetWax]
    rw [← hw]
    cases t <;> rfl

/-- **`let x_2: T = e; return x_2;` under the bound parameters parses back**, for every operator
tree `e`, with no hypotheses beyond the token-shape equality. -/
theorem parseTokens_letRet {ts : Array LToken} {t : Silmaril.Wasm.IntType} (e : OpTree)
    (h : ts.toList.map (·.tok) = boundModKinds t (letRetKinds t e)) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = boundModuleAst t (letRetWax t e) := by
  have hks := size_le_kinds 0 e
  have hlen := congrArg List.length h
  simp only [List.length_map, Array.length_toList, boundModKinds, boundPrefixKinds, letRetKinds,
    List.length_append, List.length_cons, List.length_nil] at hlen
  exact parseTokens_boundBody (boundStmts_letRet e h) (by omega) h

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundBodyParse
