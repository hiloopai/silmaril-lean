module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeParse
-- Scoped to this proof module: the parser's range loops unfold only with the bodies of
-- `Init.Data.Range.Basic` visible (as in #8446).
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: the production parser on the operator-tree module's tokens, at any locations

The pieces, in order:

* the type line `type t_0 = fn(T, T) -> T;`, whose parameters are unnamed (`frun_funcType_two`);
* the function field: the export attribute (from `ManyParse`), the header with named parameters
  (`frun_funDecl_named`), and the body `{ e; }`;
* the body: an expression statement (`frun_statement_tree`), parsed by the precedence theorem
  `frun_expr_tree`;
* the module loop and relocation to `treeAst t e`.

Fuel is explicit throughout. The module theorem runs production `parseTokens`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeParse

def sty : Silmaril.Wasm.IntType → SType
  | .i32 => .i32
  | .i64 => .i64

theorem sty_full (t : Silmaril.Wasm.IntType) : (sty t).full = Convert.numType (.int t) := by
  cases t <;> rfl

/-- `(T, T) -> T`, unnamed parameters, followed by anything. -/
theorem frun_funcType_two {ts : Array LToken} {i : Nat} {T : SType} {r : List Token}
    (h : (KL ts).drop i = .lparen :: .ident T.name :: .comma :: .ident T.name :: .rparen :: .arrow ::
      .ident T.name :: r) :
    ∃ l₁ l₂, frun (funcType ts) i =
      .ok (⟨[⟨(none, T.full), l₁⟩, ⟨(none, T.full), l₂⟩], [T.full]⟩, i + 7) := by
  obtain ⟨_, he⟩ := frun_expect (w := "'('") h
  have h1 := fdrop_succ h
  have h2 := fdrop_succ h1
  have h3 := fdrop_succ h2
  have h4 := fdrop_succ h3
  have h5 := fdrop_succ h4
  have h6 := fdrop_succ h5
  obtain ⟨s1, hs1⟩ := frun_startPos ts (i + 1)
  have hv1 := frun_valType h1
  obtain ⟨l₁, hl₁⟩ := frun_spanFrom ts s1 (i + 1 + 1)
  obtain ⟨s3, hs3⟩ := frun_startPos ts (i + 1 + 1 + 1)
  have hv3 := frun_valType h3
  obtain ⟨l₂, hl₂⟩ := frun_spanFrom ts s3 (i + 1 + 1 + 1 + 1)
  obtain ⟨_, he4⟩ := frun_expect (w := "',' or ')'") h4
  have hv6 := frun_valType h6
  have hsz := size_of_drop h
  obtain ⟨m, hm⟩ : ∃ m, ts.size = m + 1 + 1 := ⟨ts.size - 2, by simp at hsz; omega⟩
  refine ⟨l₁, l₂, ?_⟩
  rw [funcType_eq]
  simp only [frun_bind, he, Std.Legacy.Range.forIn_eq_forIn_range']
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  rw [hrs, hm]
  simp only [List.range'_succ, frun_forIn_cons, ftBody, frun_bind,
    frun_accept_no (u := .rparen) h1 (by simp), frun_accept_no (u := .rparen) h3 (by simp),
    Bool.false_eq_true, ↓reduceIte, funcParam, hs1, hs3, frun_peek h1, frun_peek2 h1, frun_peek h3,
    frun_peek2 h3, hv1, hv3, hl₁, hl₂, frun_accept_yes h2, frun_accept_no (u := .comma) h4 (by simp),
    Bool.not_true, Bool.not_false, he4, frun_pure, frun_accept_yes h5, resultType, frun_peek h6,
    show (Token.ident T.name == Token.lparen) = false by simp, hv6]
  rfl


/-- A token that, after an identifier, makes a statement a plain expression statement. -/
def stmtSafe (t : Token) : Bool := t != .equal && (compoundOp? t).isNone

theorem kinds_stmt : ∀ (p : Nat) (b : OpTree), (b.kinds p).all stmtSafe = true
  | _, .param _ => rfl
  | p, .bin o a b => by
    have ha := kinds_stmt 13 a
    have ha' := kinds_stmt (binLvl o) a
    have hb := kinds_stmt 2 b
    have hb' := kinds_stmt (binLvl o + 1) b
    have ht : stmtSafe (binTok o) = true := by
      cases o <;> (try rename_i s; cases s) <;> rfl
    simp only [OpTree.kinds]
    have hid : ∀ x, stmtSafe (.ident x) = true := fun _ => rfl
    split <;> split <;> simp [List.all_append, ha, ha', hb, hb', ht, hid] <;> decide


theorem frun_plainStatement_tree {ts : Array LToken} {i n : Nat} {e : OpTree} {r : List Token}
    (h : (KL ts).drop i = e.kinds 0 ++ .semi :: r) :
    ∃ x, frun (plainStatement ts (n + 16 * e.size + 16 + 1)) i =
      .ok (x, i + (e.kinds 0).length) ∧ relocInstr Loc.dummy x = e.wax := by
  obtain ⟨x, k, he, hw, hk⟩ := frun_expr_tree e.size e (le_refl _) n 0 .semi r i h (Or.inl (by simp))
  refine ⟨x, ?_, hw⟩
  rcases hk with rfl | rfl <;> simp only [plainStatement, frun_bind, he] <;> rfl

theorem frun_statement_tree {ts : Array LToken} {i n : Nat} {e : OpTree} {r : List Token}
    (h : (KL ts).drop i = e.kinds 0 ++ .semi :: r) :
    ∃ x, frun (statement ts (n + 16 * e.size + 16 + 1 + 1)) i =
      .ok (x, i + (e.kinds 0).length) ∧ relocInstr Loc.dummy x = e.wax := by
  obtain ⟨x, hp, hw⟩ := frun_plainStatement_tree (n := n) h
  refine ⟨x, ?_, hw⟩
  obtain ⟨t0, r0, h0⟩ : ∃ t0 r0, e.kinds 0 = t0 :: r0 := by
    rcases kinds_head 0 e with hh | ⟨_, hh⟩ <;>
    · cases hk : e.kinds 0 with
      | nil => simp [hk] at hh
      | cons t r => exact ⟨t, r, rfl⟩
  obtain ⟨t1, r1, h1⟩ : ∃ t1 r1, r0 ++ .semi :: r = t1 :: r1 := by
    cases r0 with
    | nil => exact ⟨_, _, rfl⟩
    | cons t r => exact ⟨_, _, rfl⟩
  have hd1 : (KL ts).drop i = t0 :: t1 :: r1 := by rw [h, h0, List.cons_append, h1]
  have hsafe : stmtSafe t1 = true := by
    cases r0 with
    | nil => simp at h1; rw [← h1.1]; rfl
    | cons t rr =>
      simp at h1
      have := kinds_stmt 0 e
      rw [h0, List.all_cons, Bool.and_eq_true, List.all_eq_true] at this
      exact this.2 t1 (by simp [h1.1])
  obtain ⟨s0, hs0⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hd1 rfl
  have hp' : frun (plainStatement ts (n + 16 * e.size + 17)) i = _ := hp
  simp only [statement, frun_bind, hs0, hpk, htok, frun_peek2 hd1]
  rcases kinds_head 0 e with hh | ⟨kk, hh⟩ <;> simp only [h0, List.head?_cons, Option.some.injEq] at hh <;>
    subst hh
  · exact hp'
  · cases t1 <;> first | (exfalso; simp [stmtSafe, compoundOp?] at hsafe; done) | exact hp'


theorem frun_stmtList_tree {ts : Array LToken} {i n : Nat} {e : OpTree} {r : List Token}
    (h : (KL ts).drop i = e.kinds 0 ++ .semi :: .rbrace :: r) :
    ∃ x, frun (stmtList ts (n + 16 * e.size + 16 + 1 + 1 + 1)) i =
      .ok ([x], i + (e.kinds 0).length + 1) ∧ relocInstr Loc.dummy x = e.wax := by
  obtain ⟨x, hst, hw⟩ := frun_statement_tree (n := n) h
  refine ⟨x, ?_, hw⟩
  have hs1 : (KL ts).drop (i + (e.kinds 0).length) = .semi :: .rbrace :: r := fdrop_add h
  have hs2 := fdrop_succ hs1
  have hsz := size_of_drop hs1
  obtain ⟨m, hm⟩ : ∃ m, ts.size = m + 1 + 1 := ⟨ts.size - 2, by simp at hsz; omega⟩
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  obtain ⟨t0, r0, h0⟩ : ∃ t0 r0, e.kinds 0 = t0 :: r0 := by
    rcases kinds_head 0 e with hh | ⟨_, hh⟩ <;>
    · cases hk : e.kinds 0 with
      | nil => simp [hk] at hh
      | cons t r => exact ⟨t, r, rfl⟩
  have hd : (KL ts).drop i = t0 :: (r0 ++ .semi :: .rbrace :: r) := by rw [h, h0]; rfl
  have hst' : frun (statement ts (n + 16 * e.size + 18)) i = _ := hst
  simp only [stmtList, frun_bind, Std.Legacy.Range.forIn_eq_forIn_range', hrs]
  rw [hm]
  simp only [List.range'_succ, frun_forIn_cons]
  rcases kinds_head 0 e with hh | ⟨kk, hh⟩ <;> simp only [h0, List.head?_cons, Option.some.injEq] at hh <;>
    subst hh
  · simp [frun_bind, frun_peek hd, hst', frun_accept_yes hs1, frun_peek hs2, frun_pure,
      liftE, processStmts, processStmts.go, startsExpr, startsBlockInstr]
  · simp [frun_bind, frun_peek hd, hst', frun_accept_yes hs1, frun_peek hs2, frun_pure,
      liftE, processStmts, processStmts.go, startsExpr, startsBlockInstr]


/-- The two named parameters `x_0: T, x_1: T`. -/
def twoParams (T : SType) : List SParam := [⟨Convert.localName 0, T⟩, ⟨Convert.localName 1, T⟩]

/-- `name: tn(x_0: T, x_1: T) -> T`, at any type name `tn`. -/
theorem frun_funDecl_namedT {ts : Array LToken} {i s : Nat} {name tn : String} {T : SType}
    {r : List Token}
    (h : (KL ts).drop i = .ident name :: .colon :: .ident tn ::
      (.lparen :: (paramsToks (twoParams T) ++ .rparen :: (resToks (some T) ++ .lbrace :: r)))) :
    ∃ l₁ l₂ ft, frun (funDecl ts s) i =
        .ok ((⟨name, l₁⟩, some ⟨tn, l₂⟩, some ft, false), i + 3 + 11) ∧
      ft.params.map pview = (twoParams T).map SParam.view ∧ ft.results = [T.full] := by
  obtain ⟨l₁, hi⟩ := frun_ident h
  have h1 := fdrop_succ h
  have h2 := fdrop_succ h1
  obtain ⟨l₂, hi2⟩ := frun_ident h2
  have h3 := fdrop_succ h2
  obtain ⟨ft, hft, hp, hr⟩ := frun_funcType h3
  have hlen : i + 1 + 1 + 1 + 1 + (paramsToks (twoParams T)).length + 1 + (resToks (some T)).length =
      i + 3 + 11 := by simp [paramsToks, twoParams, SParam.toks, resToks]
  rw [hlen] at hft
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 3 + 11)
  refine ⟨l₁, l₂, ft, ?_, hp, by simpa [resToks] using hr⟩
  have hc3 : (KL ts).drop (i + 1 + 1 + 1) = .lparen :: (paramsToks (twoParams T) ++ .rparen ::
      (resToks (some T) ++ .lbrace :: r)) := h3
  simp only [funDecl, frun_bind, hi, frun_accept_no (u := .bang) h1 (by simp),
    frun_accept_yes h1, frun_accept_no (u := .bang) h2 (by simp), hi2, Bool.false_eq_true,
    ↓reduceIte, frun_pure, frun_peek hc3, beq_self_eq_true, frun_map, hft, hsp, Bool.and_false,
    declSign, liftE, Bool.or_false]

theorem frun_funDecl_named {ts : Array LToken} {i s : Nat} {name : String} {T : SType}
    {r : List Token}
    (h : (KL ts).drop i = .ident name :: .colon :: .ident "t_0" ::
      (.lparen :: (paramsToks (twoParams T) ++ .rparen :: (resToks (some T) ++ .lbrace :: r)))) :
    ∃ l₁ l₂ ft, frun (funDecl ts s) i =
        .ok ((⟨name, l₁⟩, some ⟨"t_0", l₂⟩, some ft, false), i + 3 + 11) ∧
      ft.params.map pview = (twoParams T).map SParam.view ∧ ft.results = [T.full] :=
  frun_funDecl_namedT h


/-- After `fn name`: `: t_0(x_0: T, x_1: T) -> T`. -/
def hdTail (T : SType) : List Token :=
  .colon :: .ident "t_0" :: .lparen :: (paramsToks (twoParams T) ++ .rparen :: resToks (some T))

/-- The same header tail, at any type name `tn`. -/
def hdTailT (tn : String) (T : SType) : List Token :=
  .colon :: .ident tn :: .lparen :: (paramsToks (twoParams T) ++ .rparen :: resToks (some T))

theorem hdTail_length (T : SType) : (hdTail T).length = 13 := by
  simp [hdTail, paramsToks, twoParams, SParam.toks, resToks]

theorem frun_definition_tree {ts : Array LToken} {i n s : Nat} {f : String} {T : SType}
    {e : OpTree} {attrs : List Attribute} {r : List Token}
    (h : (KL ts).drop i = .fn :: .ident f :: (hdTail T ++ .lbrace :: (e.kinds 0 ++ .semi :: .rbrace :: r)))
    (ha : attrs ≠ []) :
    ∃ l₁ l₂ ft x sp, frun (definition ts (n + 16 * e.size + 16 + 1 + 1 + 1 + 1) s attrs) i =
        .ok (⟨.func ⟨f, l₁⟩ (some ⟨"t_0", l₂⟩) (some ft) (none, [x]) attrs, sp⟩,
          i + 2 + 13 + 1 + (e.kinds 0).length + 2) ∧
      ft.params.map pview = (twoParams T).map SParam.view ∧ ft.results = [T.full] ∧
      relocInstr Loc.dummy x = e.wax := by
  obtain ⟨ds, hds⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨lt', hadv, _⟩ := frun_advance h
  have h1 : (KL ts).drop (i + 1) = .ident f :: .colon :: .ident "t_0" ::
      (.lparen :: (paramsToks (twoParams T) ++ .rparen :: (resToks (some T) ++ .lbrace ::
        (e.kinds 0 ++ .semi :: .rbrace :: r)))) := by
    rw [fdrop_succ h]; simp [hdTail]
  obtain ⟨l₁, l₂, ft, hfd, hp, hr⟩ := frun_funDecl_named (s := ds) h1
  have hb : (KL ts).drop (i + 1 + 3 + 11) = .lbrace :: (e.kinds 0 ++ .semi :: .rbrace :: r) := by
    have := fdrop_add (l := .ident f :: hdTail T) (r := .lbrace :: (e.kinds 0 ++ .semi :: .rbrace :: r))
      (by rw [fdrop_succ h]; simp)
    rw [← this]; congr 1
  obtain ⟨_, he1⟩ := frun_expect (w := "'{'") hb
  have hb1 := fdrop_succ hb
  obtain ⟨x, hsl, hw⟩ := frun_stmtList_tree (n := n) hb1
  have hc : (KL ts).drop (i + 1 + 3 + 11 + 1 + (e.kinds 0).length + 1) = .rbrace :: r := by
    have := fdrop_add (l := e.kinds 0 ++ [.semi]) (r := .rbrace :: r) (by simpa using hb1)
    simpa [Nat.add_assoc] using this
  obtain ⟨_, he2⟩ := frun_expect (w := "'}'") hc
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1 + 3 + 11 + 1 + (e.kinds 0).length + 1 + 1)
  have hne : attrs.isEmpty = false := by cases attrs <;> simp_all
  refine ⟨l₁, l₂, ft, x, sp, ?_, hp, hr, hw⟩
  have hend : i + 1 + 3 + 11 + 1 + (e.kinds 0).length + 1 + 1 = i + 2 + 13 + 1 + (e.kinds 0).length + 2 := by
    omega
  rw [← hend]
  have hsl' : frun (stmtList ts (n + 16 * e.size + 19)) (i + 1 + 3 + 11 + 1) = _ := hsl
  simp only [definition, frun_bind, hds, hpk, htok, hadv, hfd, frun_peek hb,
    show (Token.lbrace == Token.quote) = false by decide, Bool.false_eq_true, ↓reduceIte, frun_pure,
    he1, hsl', he2, hne, hsp]


/-- The tokens of the exported function field with body `e`. -/
def fnTreeKinds (T : SType) (e : OpTree) : List Token :=
  attrKinds "run".toUTF8.toList ++ .fn :: .ident (Convert.funcName 0) ::
    (hdTail T ++ .lbrace :: (e.kinds 0 ++ [.semi, .rbrace]))

theorem frun_moduleField_tree {ts : Array LToken} {i n : Nat} {T : SType} {e : OpTree}
    {r : List Token} (h : (KL ts).drop i = fnTreeKinds T e ++ r) :
    ∃ l₁ l₂ l₃ l₄ ft x sp, frun (moduleField ts (n + 16 * e.size + 21)) i =
        .ok (.plain ⟨.func ⟨Convert.funcName 0, l₁⟩ (some ⟨"t_0", l₂⟩) (some ft) (none, [x])
          [exportAttr "run".toUTF8.toList l₃ l₄], sp⟩, i + (fnTreeKinds T e).length) ∧
      ft.params.map pview = (twoParams T).map SParam.view ∧ ft.results = [T.full] ∧
      relocInstr Loc.dummy x = e.wax := by
  have ha : (KL ts).drop i = attrKinds "run".toUTF8.toList ++ .fn :: (.ident (Convert.funcName 0) ::
      (hdTail T ++ .lbrace :: (e.kinds 0 ++ .semi :: .rbrace :: r))) := by
    rw [h]; simp [fnTreeKinds]
  have h0 : (KL ts).drop i = .sharp :: .lbracket :: .ident "export" :: (.equal ::
      .string "run".toUTF8.toList :: .rbracket :: .fn :: (.ident (Convert.funcName 0) ::
      (hdTail T ++ .lbrace :: (e.kinds 0 ++ .semi :: .rbrace :: r)))) := by rw [ha]; rfl
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt2, hpk2, htok2⟩ := frun_tokAt (k := 2) h0 rfl
  obtain ⟨l₃, l₄, hal⟩ := frun_attrList_one (n := n + 16 * e.size + 16) ha
  have hd : (KL ts).drop (i + 6) = .fn :: .ident (Convert.funcName 0) ::
      (hdTail T ++ .lbrace :: (e.kinds 0 ++ .semi :: .rbrace :: r)) := by
    have := fdrop_add (l := attrKinds "run".toUTF8.toList) ha
    simp only [attrKinds, List.length_cons, List.length_nil] at this
    rw [this]
  obtain ⟨l₁, l₂, ft, x, sp, hdef, hp, hr, hw⟩ :=
    frun_definition_tree (n := n) (s := s) (attrs := [exportAttr "run".toUTF8.toList l₃ l₄]) hd (by simp)
  refine ⟨l₁, l₂, l₃, l₄, ft, x, sp, ?_, hp, hr, hw⟩
  have hlen : i + 6 + 2 + 13 + 1 + (e.kinds 0).length + 2 = i + (fnTreeKinds T e).length := by
    simp [fnTreeKinds, attrKinds, hdTail_length]; omega
  have hal' : frun (attrList ts (n + 16 * e.size + 20)) i = _ := hal
  have hdef' : frun (definition ts (n + 16 * e.size + 20) s [exportAttr "run".toUTF8.toList l₃ l₄])
      (i + 6) = _ := hdef
  simp only [moduleField, frun_bind, hs, frun_peek h0, frun_peek2 h0, hpk2, htok2, hal', hdef',
    frun_pure, hlen]

/-- The tokens of `type t_0 = fn(T, T) -> T;`. -/
def typeTreeKinds (T : SType) : List Token :=
  [.type_, .ident "t_0", .equal, .fn, .lparen, .ident T.name, .comma, .ident T.name, .rparen,
    .arrow, .ident T.name, .semi]

/-- The type line `type tn = fn(T, T) -> T;`, at any type name `tn`. -/
theorem frun_moduleField_typeTreeT {ts : Array LToken} {i k : Nat} {tn : String} {T : SType}
    {r : List Token}
    (h : (KL ts).drop i = [.type_, .ident tn, .equal, .fn, .lparen, .ident T.name, .comma,
      .ident T.name, .rparen, .arrow, .ident T.name, .semi] ++ r) :
    ∃ l₀ l₁ l₂ sp, frun (moduleField ts (k + 1)) i =
      .ok (.plain ⟨.type_ [⟨(⟨tn, l₀⟩, funcSub ⟨[⟨(none, T.full), l₁⟩, ⟨(none, T.full), l₂⟩],
        [T.full]⟩), sp⟩], sp⟩, i + 12) := by
  have h0 : (KL ts).drop i = .type_ :: .ident tn :: .equal :: .fn :: .lparen :: .ident T.name ::
      .comma :: .ident T.name :: .rparen :: .arrow :: .ident T.name :: .semi :: r := h
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt2, hpk2, htok2⟩ := frun_tokAt (k := 2) h0 rfl
  obtain ⟨_, ha0, _⟩ := frun_advance h0
  have h1 := fdrop_succ h0
  obtain ⟨l₀, hi⟩ := frun_ident h1
  have h2 := fdrop_succ h1
  obtain ⟨_, he⟩ := frun_expect (w := "'='") h2
  have h3 := fdrop_succ h2
  obtain ⟨_, ha3, _⟩ := frun_advance h3
  have h4 := fdrop_succ h3
  obtain ⟨l₁, l₂, hft⟩ := frun_funcType_two h4
  have h11 : (KL ts).drop (i + 1 + 1 + 1 + 1 + 7) = .semi :: r := by
    have := fdrop_add (l := [.lparen, .ident T.name, .comma, .ident T.name, .rparen, .arrow,
      .ident T.name]) (r := .semi :: r) h4
    simpa using this
  obtain ⟨_, hsemi⟩ := frun_expect (w := "';'") h11
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1 + 1 + 1 + 1 + 7 + 1)
  refine ⟨l₀, l₁, l₂, sp, ?_⟩
  simp only [moduleField, frun_bind, hs, frun_peek h0, frun_peek2 h0, hpk2, ha0, hi,
    frun_accept_no (u := .colon) h2 (by simp), Bool.false_eq_true, ↓reduceIte, frun_peek2 h2,
    typeDefRest, he, frun_accept_no (u := .open_) h3 (by simp),
    frun_accept_no (u := .describes) h3 (by simp), frun_accept_no (u := .descriptor) h3 (by simp),
    compType, frun_peek h3, ha3, hft, hsemi, hsp, frun_pure]
  rfl

theorem frun_moduleField_typeTree {ts : Array LToken} {i k : Nat} {T : SType} {r : List Token}
    (h : (KL ts).drop i = typeTreeKinds T ++ r) :
    ∃ l₀ l₁ l₂ sp, frun (moduleField ts (k + 1)) i =
      .ok (.plain ⟨.type_ [⟨(⟨"t_0", l₀⟩, funcSub ⟨[⟨(none, T.full), l₁⟩, ⟨(none, T.full), l₂⟩],
        [T.full]⟩), sp⟩], sp⟩, i + 12) :=
  frun_moduleField_typeTreeT h


theorem size_le_kinds : ∀ (p : Nat) (e : OpTree), e.size ≤ (e.kinds p).length
  | _, .param _ => by simp [OpTree.size, OpTree.kinds]
  | p, .bin o a b => by
    have ha := size_le_kinds 13 a
    have ha' := size_le_kinds (binLvl o) a
    have hb := size_le_kinds 2 b
    have hb' := size_le_kinds (binLvl o + 1) b
    simp only [OpTree.kinds, OpTree.size]
    split <;> split <;> simp <;> omega

/-- The module token kinds, in the form the field lemmas use. -/
def treeKindsI (t : Silmaril.Wasm.IntType) (e : OpTree) : List Token :=
  typeTreeKinds (sty t) ++ fnTreeKinds (sty t) e ++ [.eof]

theorem sty_name (t : Silmaril.Wasm.IntType) : (sty t).name = tyName t := by cases t <;> rfl

theorem treeKinds_eq (t : Silmaril.Wasm.IntType) (e : OpTree) : treeKinds t e = treeKindsI t e := by
  simp [treeKinds, treeKindsI, typeTreeKinds, fnTreeKinds, attrKinds, hdTail, paramsToks, twoParams,
    SParam.toks, resToks, sty_name]

theorem parseTokens_tree {ts : Array LToken} {t : Silmaril.Wasm.IntType} {e : OpTree}
    (h : KL ts = treeKindsI t e) :
    ∃ tf ff, parseTokens ts = .ok [tf, ff] ∧
      (∃ l₀ l₁ l₂ sp, tf = ⟨.type_ [⟨(⟨"t_0", l₀⟩, funcSub ⟨[⟨(none, (sty t).full), l₁⟩,
        ⟨(none, (sty t).full), l₂⟩], [(sty t).full]⟩), sp⟩], sp⟩) ∧
      (∃ l₁ l₂ l₃ l₄ ft x sp, ff = ⟨.func ⟨Convert.funcName 0, l₁⟩ (some ⟨"t_0", l₂⟩) (some ft)
          (none, [x]) [exportAttr "run".toUTF8.toList l₃ l₄], sp⟩ ∧
        ft.params.map pview = (twoParams (sty t)).map SParam.view ∧ ft.results = [(sty t).full] ∧
        relocInstr Loc.dummy x = e.wax) := by
  have hlen := congrArg List.length h
  simp only [KL, List.length_map, Array.length_toList, treeKindsI, List.length_append,
    List.length_singleton] at hlen
  have hks := size_le_kinds 0 e
  have hfl : (fnTreeKinds (sty t) e).length = 6 + 2 + 13 + 1 + (e.kinds 0).length + 2 := by
    simp [fnTreeKinds, attrKinds, hdTail_length]; omega
  have htl : (typeTreeKinds (sty t)).length = 12 := rfl
  have h0 : (KL ts).drop 0 = typeTreeKinds (sty t) ++ (fnTreeKinds (sty t) e ++ [.eof]) := by
    simp [h, treeKindsI]
  have h0' : (KL ts).drop 0 = .type_ :: ((typeTreeKinds (sty t)).tail ++
      (fnTreeKinds (sty t) e ++ [.eof])) := by rw [h0]; rfl
  obtain ⟨TF, htf, hTF⟩ : ∃ TF, frun (moduleField ts (64 * ts.size + 62 + 1)) 0 =
      .ok (.plain TF, 0 + 12) ∧ ∃ l₀ l₁ l₂ sp, TF = ⟨.type_ [⟨(⟨"t_0", l₀⟩,
        funcSub ⟨[⟨(none, (sty t).full), l₁⟩, ⟨(none, (sty t).full), l₂⟩], [(sty t).full]⟩), sp⟩],
        sp⟩ := by
    obtain ⟨l₀, l₁, l₂, sp, htf⟩ := frun_moduleField_typeTree (k := 64 * ts.size + 62) h0
    exact ⟨_, htf, l₀, l₁, l₂, sp, rfl⟩
  have h12 : (KL ts).drop (0 + 12) = fnTreeKinds (sty t) e ++ [.eof] :=
    fdrop_add (l := typeTreeKinds _) h0
  have h12' : (KL ts).drop (0 + 12) = .sharp :: ((fnTreeKinds (sty t) e).tail ++ [.eof]) := by
    rw [h12]; rfl
  obtain ⟨FF, hff, hFF⟩ : ∃ FF, frun (moduleField ts (64 * ts.size + 62 + 1)) (0 + 12) =
      .ok (.plain FF, 0 + 12 + (fnTreeKinds (sty t) e).length) ∧
      ∃ l₁ l₂ l₃ l₄ ft x sp, FF = ⟨.func ⟨Convert.funcName 0, l₁⟩ (some ⟨"t_0", l₂⟩) (some ft)
          (none, [x]) [exportAttr "run".toUTF8.toList l₃ l₄], sp⟩ ∧
        ft.params.map pview = (twoParams (sty t)).map SParam.view ∧ ft.results = [(sty t).full] ∧
        relocInstr Loc.dummy x = e.wax := by
    obtain ⟨m₁, m₂, m₃, m₄, ft, x, sp', hff, hp, hr, hw⟩ :=
      frun_moduleField_tree (n := 64 * ts.size + 42 - 16 * e.size) h12
    have hfuel : 64 * ts.size + 42 - 16 * e.size + 16 * e.size + 21 = 64 * ts.size + 62 + 1 := by
      omega
    rw [hfuel] at hff
    exact ⟨_, hff, m₁, m₂, m₃, m₄, ft, x, sp', rfl, hp, hr, hw⟩
  have hE : (KL ts).drop (0 + 12 + (fnTreeKinds (sty t) e).length) = [.eof] := fdrop_add h12
  obtain ⟨_, he⟩ := frun_expect (w := "a module field or the end of the file") hE
  refine ⟨TF, FF, ?_, hTF, hFF⟩
  obtain ⟨M, hM⟩ : ∃ M, ts.size = M + 1 + 1 := ⟨ts.size - 2, by omega⟩
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  have hfl64 : 64 * (ts.size + 1) = 64 * ts.size + 62 + 1 + 1 := by omega
  have hrun : frun (parseModule ts) 0 = .ok ([TF, FF], 0 + 12 + (fnTreeKinds (sty t) e).length + 1) := by
    simp only [parseModule, frun_bind, hfl64, fieldList_eq, Std.Legacy.Range.forIn_eq_forIn_range',
      hrs]
    rw [show ts.size + 1 = M + 1 + 1 + 1 by omega]
    simp only [List.range'_succ, frun_forIn_cons, flBody, frun_bind, frun_peek h0',
      show (Token.type_ == Token.semi) = false by decide, Bool.false_eq_true, ↓reduceIte,
      show startsField? Token.type_ = true by decide, htf, frun_pure, frun_peek h12',
      show (Token.sharp == Token.semi) = false by decide,
      show startsField? Token.sharp = true by decide, hff, frun_peek hE,
      show (Token.eof == Token.semi) = false by decide, show startsField? Token.eof = false by decide]
    have hl : lowerFields ((#[].push (RawField.plain TF)).push (RawField.plain FF)).toList =
        .ok [TF, FF] := by
      have := lowerFields_go_plain [TF, FF] []
      simpa [lowerFields] using this
    simp only [hl, liftE, frun_pure, he]
  show (parseModule ts).run' 0 = _
  have : (parseModule ts).run' 0 = (frun (parseModule ts) 0).map Prod.fst := rfl
  rw [this, hrun]; rfl


theorem reloc_param {lp : Located (Option Ident × ValType)} {x : String} {T : SType}
    (h : pview lp = (some x, T.full)) :
    (⟨(lp.desc.1.map (relocIdent Loc.dummy), relocValType Loc.dummy lp.desc.2), Loc.dummy⟩ :
      Located (Option Ident × ValType)) = Convert.L (some (Convert.ident x), T.full) := by
  obtain ⟨⟨o, v⟩, l⟩ := lp
  simp only [pview, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  cases o with
  | none => simp at h1
  | some y =>
    simp at h1
    obtain ⟨yd, yl⟩ := y
    simp at h1; subst h1
    cases T <;> rfl

theorem reloc_ft {ft : FuncType} {T : SType}
    (hp : ft.params.map pview = (twoParams T).map SParam.view) (hr : ft.results = [T.full]) :
    relocFuncType Loc.dummy ft = ⟨[Convert.L (some (Convert.ident (Convert.localName 0)), T.full),
      Convert.L (some (Convert.ident (Convert.localName 1)), T.full)], [T.full]⟩ := by
  obtain ⟨ps, rs⟩ := ft
  simp only at hp hr
  subst hr
  rcases ps with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, rest⟩⟩⟩ <;>
    simp only [List.map_cons, List.map_nil, twoParams, SParam.view, List.cons.injEq,
      reduceCtorEq, and_false] at hp
  simp only [relocFuncType, List.map_cons, List.map_nil, reloc_param hp.1, reloc_param hp.2.1]
  cases T <;> rfl

theorem parseTokens_treeKinds {ts : Array LToken} {t : Silmaril.Wasm.IntType} {e : OpTree}
    (h : ts.toList.map (·.tok) = treeKinds t e) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = treeAst t e := by
  obtain ⟨TF, FF, hp, ⟨l₀, l₁, l₂, sp, rfl⟩, ⟨m₁, m₂, m₃, m₄, ft, x, sp', rfl, hpv, hr, hw⟩⟩ :=
    parseTokens_tree (ts := ts) (by rw [← treeKinds_eq]; exact h)
  refine ⟨_, hp, ?_⟩
  simp only [relocModule, relocLocatedFields, relocLocatedField, relocField, Option.map_some,
    reloc_ft hpv hr]
  simp only [relocRecType, List.map_cons, List.map_nil, relocSubType, funcSub, relocCompType,
    relocFuncType, relocInstrs, hw, treeAst, treeField]
  rw [typeName_zero]
  cases t <;> rfl

theorem parseTokens_treeKinds_sameUpToLoc {ts : Array LToken} {t : Silmaril.Wasm.IntType}
    {e : OpTree} (h : ts.toList.map (·.tok) = treeKinds t e) :
    ∃ p, parseTokens ts = .ok p ∧ SameUpToLoc p (treeAst t e) := by
  obtain ⟨p, hp, hr⟩ := parseTokens_treeKinds h
  exact ⟨p, hp, (sameUpToLoc_iff Loc.dummy).mpr (by rw [← hr, relocModule_relocModule])⟩

theorem parseString_render_of {t : Silmaril.Wasm.IntType} {e : OpTree}
    (hT : Task.renderLexTree t e) :
    ∃ s p, Render.render (treeAst t e) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = treeAst t e := by
  obtain ⟨s, ts, hr, hl, hk⟩ := hT
  obtain ⟨p, hp, hrel⟩ := parseTokens_treeKinds hk
  exact ⟨s, p, hr, by simp only [parseString, parseBytes, hl, hp], hrel⟩

theorem sourcePrefix_of (t : Silmaril.Wasm.IntType) (e : OpTree) (hT : Task.renderLexTree t e) :
    (RoundTrip.sourcePrefix (treeMod t (e.code t))).map (relocModule Loc.dummy) =
      .ok (treeAst t e) := by
  obtain ⟨s, p, hr, hp, hrel⟩ := parseString_render_of hT
  rw [RoundTrip.sourcePrefix_of_stages _ _ _ _ (decompile_treeMod t e) hr hp]
  simp [Except.map, hrel]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse
