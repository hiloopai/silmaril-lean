module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstModuleParse.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.NumModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamManyParse
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: the constant-module parser skeleton, with a body window

The constant module `type t_0 = fn() -> T; #[export = "run"] fn f_0: t_0() -> T { body; }` and
the end of file, for any result type `T` and any body window `body`. The attribute steps are
`ManyParse`'s; the type, header and field steps are stated for any `T` (`ManyParse` fixes `i32`).

The body is an explicit hook. `BodyHead body` fixes the first token, so production `statement`
reads a plain expression statement, and `BodyExprFrom ts body lit d` is the parser hypothesis: at
every cursor where `body` is followed by `;`, production `expr` with fuel `n + 4`, for every
`n ≥ d`, consumes exactly `body` and returns `lit` up to locations. Both stay local to these
lemmas. The module theorem reaches the body with `n = 64 × tokens + 54`, so any `d ≤ 54` is
enough (`parseTokens_constBody_from`); `BodyExpr` is the case `d = 0`.

* `frun_statement_body`, `frun_stmtList_body`: the body `{ body; }` statement list;
* `frun_moduleField_type`, `frun_moduleField_fn`: the two fields, at any cursor and suffix, with
  `moduleField` fuel `k + 1` and `k + 9`;
* `parseTokens_const`: production `parseTokens` on `constModKinds T body`;
* `reloc_const`, `parseTokens_constBody`: up to locations, that is `constModuleAst T lit`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstModuleParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse
  (range_cons size_of_drop frun_attrList_one exportAttr attrKinds funcSub)

/-- **The parser hypothesis on a body window**: wherever `body` is followed by `;`, production
`expr` consumes exactly `body` and returns `lit` up to locations. -/
def BodyExpr (ts : Array LToken) (body : List Token) (lit : Instr Loc) : Prop :=
  ∀ n i r, (KL ts).drop i = body ++ .semi :: r →
    ∃ e, frun (expr ts (n + 4) 0 false) i = .ok ((e, .plain), i + body.length) ∧
      relocInstr Loc.dummy e = lit

/-- The parser hypothesis from a minimum fuel: for every `n ≥ d`. -/
def BodyExprFrom (ts : Array LToken) (body : List Token) (lit : Instr Loc) (d : Nat) : Prop :=
  ∀ n i r, d ≤ n → (KL ts).drop i = body ++ .semi :: r →
    ∃ e, frun (expr ts (n + 4) 0 false) i = .ok ((e, .plain), i + body.length) ∧
      relocInstr Loc.dummy e = lit

theorem BodyExpr.from {ts : Array LToken} {body : List Token} {lit : Instr Loc}
    (h : BodyExpr ts body lit) : BodyExprFrom ts body lit 0 :=
  fun n i r _ hd => h n i r hd

/-! ## The body -/

theorem frun_statement_body {ts : Array LToken} {i n : Nat} {body : List Token}
    {lit : Instr Loc} {r : List Token} (hhd : BodyHead body) {d : Nat}
    (hbe : BodyExprFrom ts body lit d) (hdn : d ≤ n)
    (h : (KL ts).drop i = body ++ .semi :: r) :
    ∃ e, frun (statement ts (n + 6)) i = .ok (e, i + body.length) ∧
      relocInstr Loc.dummy e = lit := by
  obtain ⟨e, he, hl⟩ := hbe n i r hdn h
  refine ⟨e, ?_, hl⟩
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨t0, rest, rfl, ht0⟩ := hhd
  have h' : (KL ts).drop i = t0 :: (rest ++ .semi :: r) := by rw [h]; rfl
  obtain ⟨u, hp2⟩ : ∃ u, frun (peek2 ts) i = .ok (u, i) := by
    cases hr : rest with
    | nil => exact ⟨_, frun_peek2 (by rw [h', hr]; rfl)⟩
    | cons t1 rest' => exact ⟨_, frun_peek2 (by rw [h', hr]; rfl)⟩
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h' rfl
  rcases ht0 with rfl | rfl | rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
  · simp only [statement, frun_bind, hs, hpk, htok, hp2, plainStatement, he, frun_pure]

theorem bodyHead_facts {body : List Token} (hhd : BodyHead body) :
    ∃ t0 rest, body = t0 :: rest ∧ startsBlockInstr t0 = false ∧
      startsExpr t0 = true ∧ t0 ≠ .semi ∧ t0 ≠ .sharp := by
  obtain ⟨t0, rest, rfl, ht0⟩ := hhd
  refine ⟨t0, rest, rfl, ?_⟩
  rcases ht0 with rfl | rfl | rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    simp [startsBlockInstr, startsExpr]

theorem frun_stmtList_body {ts : Array LToken} {i n : Nat} {body : List Token}
    {lit : Instr Loc} {r : List Token} (hhd : BodyHead body) {d : Nat}
    (hbe : BodyExprFrom ts body lit d) (hdn : d ≤ n)
    (h : (KL ts).drop i = body ++ .semi :: .rbrace :: r) :
    ∃ e, frun (stmtList ts (n + 7)) i = .ok ([e], i + body.length + 1) ∧
      relocInstr Loc.dummy e = lit := by
  obtain ⟨e, he, hl⟩ := frun_statement_body (n := n) hhd hbe hdn h
  refine ⟨e, ?_, hl⟩
  have hs1 : (KL ts).drop (i + body.length) = .semi :: .rbrace :: r := fdrop_add h
  have hs2 := fdrop_succ hs1
  have hsz := size_of_drop hs1
  obtain ⟨m, hm⟩ : ∃ m, ts.size = m + 1 + 1 := ⟨ts.size - 2, by simp at hsz; omega⟩
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  obtain ⟨t0, rest, hk, HD1, HD2, hns, hnh⟩ := bodyHead_facts hhd
  have h2 : (KL ts).drop i = t0 :: (rest ++ .semi :: .rbrace :: r) := by rw [h, hk]; rfl
  have HD3 : startsBlockInstr .rbrace = false := rfl
  have HD4 : startsExpr .rbrace = false := rfl
  simp only [stmtList, frun_bind, Std.Legacy.Range.forIn_eq_forIn_range', hrs]
  rw [hm]
  simp only [List.range'_succ, frun_forIn_cons]
  have he' : frun (statement ts (n + 6)) i = _ := he
  simp [frun_bind, frun_peek h2, he', frun_accept_yes hs1, frun_peek hs2, frun_pure,
    liftE, processStmts, processStmts.go, HD1, HD2, HD3, HD4, hns, hnh]

/-! ## The type line and the header, for any result type -/

/-- `() -> T`, followed by anything. -/
theorem frun_funcType_unit {ts : Array LToken} {i : Nat} {st : SType} {r : List Token}
    (h : (KL ts).drop i = .lparen :: .rparen :: .arrow :: .ident st.name :: r) :
    ∃ ft, frun (funcType ts) i = .ok (ft, i + 4) ∧ ft.params = [] ∧ ft.results = [st.full] := by
  obtain ⟨lt, he⟩ := frun_expect (w := "'('") h
  have h1 := fdrop_succ h
  obtain ⟨acc, hloop, hacc⟩ := params_loop [] #[] (i + 1) (List.range' 0 (ts.size + 1)) _
    (by simpa [paramsToks] using h1) (by simp)
  have h2 : (KL ts).drop (i + 1 + 1) = .arrow :: .ident st.name :: r := fdrop_succ h1
  have h3 := fdrop_succ h2
  have hv := frun_valType (t := st) h3
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  have hacc' : acc.toList = [] := by simpa using hacc
  refine ⟨{ params := acc.toList, results := [st.full] }, ?_, hacc', rfl⟩
  simp only [paramsToks, List.length_nil, Nat.add_zero] at hloop
  rw [funcType_eq]
  simp only [frun_bind, he, Std.Legacy.Range.forIn_eq_forIn_range', hrs, hloop,
    frun_accept_yes h2, ↓reduceIte, resultType, frun_peek h3,
    show (Token.ident st.name == Token.lparen) = false by simp, Bool.false_eq_true, hv,
    frun_pure]

/-- `name : t_0 () -> T`, as `funDecl` reads it after `fn`. -/
theorem frun_funDecl_ref {ts : Array LToken} {i s : Nat} {st : SType} {name : String}
    {r : List Token}
    (h : (KL ts).drop i = .ident name :: .colon :: .ident "t_0" :: .lparen :: .rparen :: .arrow ::
      .ident st.name :: r) :
    ∃ l₁ l₂ ft, frun (funDecl ts s) i =
        .ok ((⟨name, l₁⟩, some ⟨"t_0", l₂⟩, some ft, false), i + 7) ∧
      ft.params = [] ∧ ft.results = [st.full] := by
  obtain ⟨l₁, hi⟩ := frun_ident h
  have h1 := fdrop_succ h
  have h2 := fdrop_succ h1
  obtain ⟨l₂, hi2⟩ := frun_ident h2
  have h3 := fdrop_succ h2
  obtain ⟨ft, hft, hp, hr⟩ := frun_funcType_unit h3
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1 + 1 + 1 + 4)
  refine ⟨l₁, l₂, ft, ?_, hp, hr⟩
  simp only [funDecl, frun_bind, hi, frun_accept_no (u := .bang) h1 (by simp),
    frun_accept_yes h1, frun_accept_no (u := .bang) h2 (by simp), hi2, Bool.false_eq_true,
    ↓reduceIte, frun_pure, frun_peek h3, beq_self_eq_true, frun_map, hft, hsp, Bool.and_false,
    declSign, liftE, Bool.or_false]

/-- The tokens of `type t_0 = fn() -> T;`. -/
def typeKinds (st : SType) : List Token :=
  [.type_, .ident "t_0", .equal, .fn, .lparen, .rparen, .arrow, .ident st.name, .semi]

/-- A parsed `type t_0 = fn() -> T;`, located anywhere. -/
def TypeAt (st : SType) (lf : Located (ModuleField Loc)) : Prop :=
  ∃ l₁ l₂ ft, lf.desc = .type_ [⟨(⟨"t_0", l₁⟩, funcSub ft), l₂⟩] ∧ ft.params = [] ∧
    ft.results = [st.full]

theorem frun_moduleField_type {ts : Array LToken} {i k : Nat} {st : SType} {r : List Token}
    (h : (KL ts).drop i = typeKinds st ++ r) :
    ∃ lf, frun (moduleField ts (k + 1)) i = .ok (.plain lf, i + 9) ∧ TypeAt st lf := by
  have h0 : (KL ts).drop i = .type_ :: .ident "t_0" :: .equal :: .fn :: .lparen :: .rparen ::
      .arrow :: .ident st.name :: .semi :: r := h
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt2, hpk2, htok2⟩ := frun_tokAt (k := 2) h0 rfl
  obtain ⟨_, ha0, _⟩ := frun_advance h0
  have h1 := fdrop_succ h0
  obtain ⟨l₁, hi⟩ := frun_ident h1
  have h2 := fdrop_succ h1
  obtain ⟨_, he⟩ := frun_expect (w := "'='") h2
  have h3 := fdrop_succ h2
  obtain ⟨_, ha3, _⟩ := frun_advance h3
  have h4 := fdrop_succ h3
  obtain ⟨ft, hft, hp, hr⟩ := frun_funcType_unit h4
  have h8 : (KL ts).drop (i + 1 + 1 + 1 + 1 + 4) = .semi :: r := by
    have := fdrop_add (l := [.lparen, .rparen, .arrow, .ident st.name]) (r := .semi :: r) h4
    simpa using this
  obtain ⟨_, hsemi⟩ := frun_expect (w := "';'") h8
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1 + 1 + 1 + 1 + 4 + 1)
  refine ⟨⟨.type_ [⟨(⟨"t_0", l₁⟩, funcSub ft), sp⟩], sp⟩, ?_, ⟨l₁, sp, ft, rfl, hp, hr⟩⟩
  simp only [moduleField, frun_bind, hs, frun_peek h0, frun_peek2 h0, hpk2, ha0, hi,
    frun_accept_no (u := .colon) h2 (by simp), Bool.false_eq_true, ↓reduceIte, frun_peek2 h2,
    typeDefRest, he, frun_accept_no (u := .open_) h3 (by simp),
    frun_accept_no (u := .describes) h3 (by simp), frun_accept_no (u := .descriptor) h3 (by simp),
    compType, frun_peek h3, ha3, hft, hsemi, hsp, frun_pure]
  rfl

/-! ## The function field -/

/-- The header tokens `fn <f>: t_0() -> T {`. -/
def headKinds (f : String) (st : SType) : List Token :=
  [.fn, .ident f, .colon, .ident "t_0", .lparen, .rparen, .arrow, .ident st.name, .lbrace]

/-- The tokens of the field `#[export = <bs>] fn <f>: t_0() -> T { body; }`. -/
def fnKinds (bs : List UInt8) (f : String) (st : SType) (body : List Token) :
    List Token :=
  attrKinds bs ++ headKinds f st ++ body ++ [.semi, .rbrace]

/-- A parsed constant function field, located anywhere. -/
def FnAt (bs : List UInt8) (f : String) (st : SType) (lit : Instr Loc)
    (lf : Located (ModuleField Loc)) : Prop :=
  ∃ l₁ l₂ l₃ l₄ ft e, lf.desc = .func ⟨f, l₁⟩ (some ⟨"t_0", l₂⟩) (some ft) (none, [e])
      [exportAttr bs l₃ l₄] ∧
    ft.params = [] ∧ ft.results = [st.full] ∧ relocInstr Loc.dummy e = lit

theorem frun_definition_fn {ts : Array LToken} {i n s : Nat} {f : String} {st : SType}
    {body : List Token} {lit : Instr Loc} {attrs : List Attribute} {r : List Token}
    (hhd : BodyHead body) {d : Nat} (hbe : BodyExprFrom ts body lit d) (hdn : d ≤ n)
    (h : (KL ts).drop i = headKinds f st ++ body ++ .semi :: .rbrace :: r)
    (ha : attrs ≠ []) :
    ∃ l₁ l₂ ft e sp, frun (definition ts (n + 8) s attrs) i =
        .ok (⟨.func ⟨f, l₁⟩ (some ⟨"t_0", l₂⟩) (some ft) (none, [e]) attrs, sp⟩,
          i + 9 + body.length + 2) ∧
      ft.params = [] ∧ ft.results = [st.full] ∧ relocInstr Loc.dummy e = lit := by
  have h0 : (KL ts).drop i = .fn :: (.ident f :: .colon :: .ident "t_0" :: .lparen :: .rparen ::
      .arrow :: .ident st.name :: (.lbrace ::
        (body ++ .semi :: .rbrace :: r))) := by
    rw [h]; simp [headKinds]
  obtain ⟨ds, hds⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h0 rfl
  obtain ⟨lt', hadv, _⟩ := frun_advance h0
  obtain ⟨l₁, l₂, ft, hfd, hp, hr⟩ := frun_funDecl_ref (s := ds) (fdrop_succ h0)
  have hb : (KL ts).drop (i + 1 + 7) =
      .lbrace :: (body ++ .semi :: .rbrace :: r) :=
    fdrop_add (l := [.ident f, .colon, .ident "t_0", .lparen, .rparen, .arrow, .ident st.name])
      (fdrop_succ h0)
  obtain ⟨_, he1⟩ := frun_expect (w := "'{'") hb
  have hb1 := fdrop_succ hb
  obtain ⟨e, hsl, hl⟩ := frun_stmtList_body (n := n) hhd hbe hdn hb1
  have hc : (KL ts).drop (i + 1 + 7 + 1 + body.length + 1) =
      .rbrace :: r := by
    have := fdrop_add (l := body ++ [.semi]) (r := .rbrace :: r)
      (by simpa using hb1)
    simpa [Nat.add_assoc] using this
  obtain ⟨_, he2⟩ := frun_expect (w := "'}'") hc
  obtain ⟨sp, hsp⟩ :=
    frun_spanFrom ts s (i + 1 + 7 + 1 + body.length + 1 + 1)
  have hne : attrs.isEmpty = false := by cases attrs <;> simp_all
  refine ⟨l₁, l₂, ft, e, sp, ?_, hp, hr, hl⟩
  have hend : i + 1 + 7 + 1 + body.length + 1 + 1 =
      i + 9 + body.length + 2 := by omega
  rw [← hend]
  have hsl' : frun (stmtList ts (n + 7)) (i + 1 + 7 + 1) = _ := hsl
  simp only [definition, frun_bind, hds, hpk, htok, hadv, hfd, frun_peek hb,
    show (Token.lbrace == Token.quote) = false by decide, Bool.false_eq_true, ↓reduceIte,
    frun_pure, he1, hsl', he2, hne, hsp]

theorem fnKinds_length (bs : List UInt8) (f : String) (st : SType) (body : List Token) :
    (fnKinds bs f st body).length = 6 + 9 + body.length + 2 := by
  simp [fnKinds, attrKinds, headKinds]; omega

theorem frun_moduleField_fn {ts : Array LToken} {i k : Nat} {bs : List UInt8} {f : String}
    {st : SType} {body : List Token} {lit : Instr Loc} {r : List Token}
    (hhd : BodyHead body) {d : Nat} (hbe : BodyExprFrom ts body lit d) (hdk : d ≤ k)
    (h : (KL ts).drop i = fnKinds bs f st body ++ r) :
    ∃ lf, frun (moduleField ts (k + 9)) i =
      .ok (.plain lf, i + (fnKinds bs f st body).length) ∧ FnAt bs f st lit lf := by
  have ha : (KL ts).drop i = attrKinds bs ++ .fn :: ((headKinds f st).tail ++
      body ++ .semi :: .rbrace :: r) := by
    rw [h]; simp [fnKinds, headKinds]
  have h0 : (KL ts).drop i = .sharp :: .lbracket :: .ident "export" :: (.equal :: .string bs ::
      .rbracket :: .fn :: ((headKinds f st).tail ++
      body ++ .semi :: .rbrace :: r)) := by
    rw [ha]; rfl
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt2, hpk2, htok2⟩ := frun_tokAt (k := 2) h0 rfl
  obtain ⟨l₃, l₄, hal⟩ := frun_attrList_one (n := k + 1 + 1 + 1 + 1) ha
  have hd : (KL ts).drop (i + 6) =
      headKinds f st ++ body ++ .semi :: .rbrace :: r := by
    have := fdrop_add (l := attrKinds bs) ha
    simp only [attrKinds, List.length_cons, List.length_nil] at this
    rw [this]; simp [headKinds]
  obtain ⟨l₁, l₂, ft, e, sp, hdef, hp, hr, hl⟩ :=
    frun_definition_fn (n := k) (s := s) (attrs := [exportAttr bs l₃ l₄]) hhd hbe hdk hd (by simp)
  refine ⟨⟨.func ⟨f, l₁⟩ (some ⟨"t_0", l₂⟩) (some ft) (none, [e]) [exportAttr bs l₃ l₄], sp⟩, ?_,
    ⟨l₁, l₂, l₃, l₄, ft, e, rfl, hp, hr, hl⟩⟩
  have hlen : i + 6 + 9 + body.length + 2 =
      i + (fnKinds bs f st body).length := by
    rw [fnKinds_length]; omega
  have hal' : frun (attrList ts (k + 8)) i = _ := hal
  have hdef' : frun (definition ts (k + 8) s [exportAttr bs l₃ l₄]) (i + 6) = _ := hdef
  simp only [moduleField, frun_bind, hs, frun_peek h0, frun_peek2 h0, hpk2, htok2, hal', hdef',
    frun_pure, hlen]

/-! ## The module -/

theorem constModKinds_eq (st : SType) (body : List Token) :
    constModKinds st.name body =
      typeKinds st ++ (fnKinds "run".toUTF8.toList "f_0" st body ++ [.eof]) := by
  simp [constModKinds, numPrefixKinds, typeKinds, fnKinds, attrKinds, headKinds]

/-- **Token-level parse of the constant module**, at any locations. -/
theorem parseTokens_const {ts : Array LToken} {st : SType} {body : List Token} {lit : Instr Loc}
    (hhd : BodyHead body) {d : Nat} (hbe : BodyExprFrom ts body lit d) (hd54 : d ≤ 54)
    (h : KL ts = constModKinds st.name body) :
    ∃ tf lf, parseTokens ts = .ok [tf, lf] ∧ TypeAt st tf ∧
      FnAt "run".toUTF8.toList "f_0" st lit lf := by
  rw [constModKinds_eq] at h
  have h0 : (KL ts).drop 0 = typeKinds st ++ (fnKinds "run".toUTF8.toList "f_0" st body ++
      [.eof]) := by simp [h]
  have h0' : (KL ts).drop 0 = .type_ :: ((typeKinds st).tail ++
      (fnKinds "run".toUTF8.toList "f_0" st body ++ [.eof])) := by rw [h0]; rfl
  have hsz : 2 ≤ ts.size := by
    have h1 := congrArg List.length h
    simp only [KL, List.length_map, Array.length_toList, List.length_append, typeKinds,
      List.length_cons, List.length_nil] at h1
    omega
  obtain ⟨m, hm⟩ : ∃ m, ts.size = m + 1 + 1 := ⟨ts.size - 2, by omega⟩
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  obtain ⟨tf, htf, htv⟩ := frun_moduleField_type (k := 64 * ts.size + 62) h0
  have h9 : (KL ts).drop (0 + 9) = fnKinds "run".toUTF8.toList "f_0" st body ++ [.eof] :=
    fdrop_add (l := typeKinds st) h0
  have h9' : (KL ts).drop (0 + 9) = .sharp ::
      ((fnKinds "run".toUTF8.toList "f_0" st body).tail ++ [.eof]) := by rw [h9]; rfl
  obtain ⟨lf, hlf, hlv⟩ := frun_moduleField_fn (k := 64 * ts.size + 54) hhd hbe (by omega) h9
  have he : (KL ts).drop (0 + 9 + (fnKinds "run".toUTF8.toList "f_0" st body).length) =
      [.eof] := fdrop_add h9
  obtain ⟨lt, hex⟩ := frun_expect (w := "a module field or the end of the file") he
  refine ⟨tf, lf, ?_, htv, hlv⟩
  have hfl : 64 * (ts.size + 1) = 64 * ts.size + 62 + 1 + 1 := by omega
  have hk : 64 * ts.size + 54 + 9 = 64 * ts.size + 62 + 1 := by omega
  rw [hk] at hlf
  have hrun : frun (parseModule ts) 0 = .ok ([tf, lf],
      0 + 9 + (fnKinds "run".toUTF8.toList "f_0" st body).length + 1) := by
    simp only [parseModule, frun_bind, hfl, fieldList_eq, Std.Legacy.Range.forIn_eq_forIn_range',
      hrs]
    rw [show List.range' 0 (ts.size + 1) = 0 :: 1 :: 2 :: List.range' 3 m by
      rw [hm]; simp [List.range'_succ]]
    simp only [frun_forIn_cons]
    simp only [Nat.zero_add] at htf hlf he hex h9'
    have htf' : frun (moduleField ts (64 * ts.size + 63)) 0 = _ := htf
    have hlf' : frun (moduleField ts (64 * ts.size + 63)) 9 = _ := hlf
    generalize 9 + (fnKinds "run".toUTF8.toList "f_0" st body).length = j at hlf' he hex ⊢
    simp [flBody, frun_bind, frun_map, frun_peek h0', frun_peek h9', frun_peek he, htf', hlf',
      frun_pure,
      startsField?, liftE, lowerFields, lowerFields.go, hex]
  show (parseModule ts).run' 0 = _
  have : (parseModule ts).run' 0 = (frun (parseModule ts) 0).map Prod.fst := rfl
  rw [this, hrun]; rfl

/-! ## Up to locations -/

theorem reloc_const {st : SType} {lit : Instr Loc} {tf lf : Located (ModuleField Loc)}
    (ht : TypeAt st tf) (hf : FnAt "run".toUTF8.toList "f_0" st lit lf) :
    relocModule Loc.dummy [tf, lf] = constModuleAst st.full lit := by
  obtain ⟨l₁, l₂, ⟨ps, rs⟩, hd, hp, hr⟩ := ht
  obtain ⟨d, l⟩ := tf
  simp only at hd hp hr
  subst hd hp hr
  obtain ⟨m₁, m₂, m₃, m₄, ⟨ps', rs'⟩, e, hd', hp', hr', hl⟩ := hf
  obtain ⟨d', l'⟩ := lf
  simp only at hd' hp' hr'
  subst hd' hp' hr'
  unfold constModuleAst
  rw [typeName_zero, funcName_zero, ← hl]
  simp only [relocModule, relocLocatedFields]
  cases st <;> rfl

/-- **The generic composition**: a constant module with any result type and any body window
satisfying the head shape and the parser hypothesis parses to `constModuleAst T lit`, up to
locations. -/
theorem parseTokens_constBody_from {ts : Array LToken} {st : SType} {body : List Token}
    {lit : Instr Loc} {d : Nat} (hhd : BodyHead body) (hbe : BodyExprFrom ts body lit d)
    (hd54 : d ≤ 54) (h : ts.toList.map (·.tok) = constModKinds st.name body) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = constModuleAst st.full lit := by
  obtain ⟨tf, lf, hp, ht, hf⟩ := parseTokens_const hhd hbe hd54 h
  exact ⟨_, hp, reloc_const ht hf⟩

/-- The same, with the parser hypothesis at every fuel. -/
theorem parseTokens_constBody {ts : Array LToken} {st : SType} {body : List Token}
    {lit : Instr Loc} (hhd : BodyHead body) (hbe : BodyExpr ts body lit)
    (h : ts.toList.map (·.tok) = constModKinds st.name body) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = constModuleAst st.full lit :=
  parseTokens_constBody_from hhd hbe.from (Nat.zero_le _) h

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstModuleParse
