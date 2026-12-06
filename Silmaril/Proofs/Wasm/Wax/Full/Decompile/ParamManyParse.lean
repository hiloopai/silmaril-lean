module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamTwo
-- Scoped to this proof module: the parser's range loops unfold only with the bodies of
-- `Init.Data.Range.Basic` visible (as in #8446).
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: the production parser on the list template's tokens, at any locations

The parser is stepped through the token window of each field with the drop-window lemmas of
the fragment lane's `ParseGrammar` proofs (`KL`, `frun`, `frun_peek`, `frun_advance`, ...):
a hypothesis `(KL ts).drop i = l ++ r` fixes the token kinds from position `i` on and leaves the
suffix `r` and every location arbitrary. Fuel is explicit: a constant function field parses at
`moduleField` fuel `k + 9` for every `k`, and the type field at `k + 1`. The module theorem runs
production `parseTokens`, whose fuel is `64 × (tokens + 1)`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem range_cons (ts : Array LToken) :
    List.range' 0 (ts.size + 1) = 0 :: List.range' 1 ts.size := by
  simp [List.range'_succ]

/-- Tokens that end an expression. -/
def Stop (t : Token) : Prop := t = .semi ∨ t = .rbracket ∨ t = .rbrace

theorem frun_exprTail_stop {ts : Array LToken} {i n mp : Nat} {dtop : Bool} {s : Nat}
    {lhs : Instr Loc} {k : Kind} {t : Token} {r : List Token}
    (h : (KL ts).drop i = t :: r) (ht : Stop t) :
    frun (exprTail ts (n + 1) mp dtop s lhs k) i = .ok ((lhs, k), i) := by
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  rcases ht with rfl | rfl | rfl <;>
  · simp only [exprTail, frun_bind, Std.Legacy.Range.forIn_eq_forIn_range', hrs, range_cons,
      frun_forIn_cons, hpk, htok]
    simp [binOpOf?, frun_pure]


theorem frun_operand_leaf {ts : Array LToken} {i n : Nat} {t : Token} {r : List Token}
    (h : (KL ts).drop i = t :: r) {d : InstrDesc Loc}
    (ht : (∃ x, t = .int x ∧ d = .int x) ∨ (∃ bs, t = .string bs ∧ d = .string none bs)) :
    ∃ l, frun (operand ts (n + 1)) i = .ok ((mkI d l, .plain), i + 1) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨lt', ha, _⟩ := frun_advance h
  refine ⟨lt.loc, ?_⟩
  rcases ht with ⟨x, rfl, rfl⟩ | ⟨bs, rfl, rfl⟩ <;>
  · simp only [operand, frun_bind, hs, hpk, htok, ha, frun_pure]

theorem frun_expr_leaf {ts : Array LToken} {i n mp : Nat} {dtop : Bool} {t u : Token} {r : List Token}
    (h : (KL ts).drop i = t :: u :: r) (hu : Stop u) {d : InstrDesc Loc}
    (ht : (∃ x, t = .int x ∧ d = .int x) ∨ (∃ bs, t = .string bs ∧ d = .string none bs)) :
    ∃ l, frun (expr ts (n + 1 + 1) mp dtop) i = .ok ((mkI d l, .plain), i + 1) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨l, hop⟩ := frun_operand_leaf (n := n) h ht
  refine ⟨l, ?_⟩
  simp only [expr, frun_bind, hs, hop, frun_exprTail_stop (fdrop_succ h) hu]

theorem frun_operand_neg {ts : Array LToken} {i n : Nat} {x : String} {u : Token} {r : List Token}
    (h : (KL ts).drop i = .minus :: .int x :: u :: r) (hu : Stop u) :
    ∃ l₁ l₂ l₃, frun (operand ts (n + 1 + 1 + 1)) i =
      .ok ((mkI (.unOp ⟨.neg, l₁⟩ (mkI (.int x) l₂)) l₃, .plain), i + 1 + 1) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨lt', ha, _⟩ := frun_advance h
  obtain ⟨l, he⟩ := frun_expr_leaf (n := n) (mp := 13) (dtop := false) (fdrop_succ h) hu
    (d := .int x) (Or.inl ⟨x, rfl, rfl⟩)
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1 + 1)
  refine ⟨lt.loc, l, sp, ?_⟩
  simp only [operand, frun_bind, hs, hpk, htok, ha, he, hsp, frun_pure]


/-- The token kinds of an `i32` literal: optional `-`, then the digits. -/
def litKinds (neg : Bool) (x : String) : List Token :=
  (if neg then [.minus] else []) ++ [.int x]

/-- A parsed literal, located anywhere. -/
def LitAt (neg : Bool) (x : String) (e : Instr Loc) : Prop :=
  relocInstr Loc.dummy e =
    if neg then Instr.noLoc (.unOp (Located.noLoc .neg) (Instr.noLoc (.int x)))
    else Instr.noLoc (.int x)

theorem frun_expr_lit {ts : Array LToken} {i n : Nat} {neg : Bool} {x : String} {u : Token}
    {r : List Token} (h : (KL ts).drop i = litKinds neg x ++ u :: r) (hu : Stop u) :
    ∃ e, frun (expr ts (n + 1 + 1 + 1 + 1) 0 false) i = .ok ((e, .plain), i + (litKinds neg x).length) ∧
      LitAt neg x e := by
  cases neg with
  | false =>
    obtain ⟨l, he⟩ := frun_expr_leaf (n := n + 1 + 1) (mp := 0) (dtop := false) h hu
      (d := .int x) (Or.inl ⟨x, rfl, rfl⟩)
    exact ⟨_, he, rfl⟩
  | true =>
    have h' : (KL ts).drop i = .minus :: .int x :: u :: r := h
    obtain ⟨s, hs⟩ := frun_startPos ts i
    obtain ⟨l₁, l₂, l₃, hop⟩ := frun_operand_neg (n := n) h' hu
    have h2 : (KL ts).drop (i + 1 + 1) = u :: r := fdrop_succ (fdrop_succ h')
    refine ⟨mkI (.unOp ⟨.neg, l₁⟩ (mkI (.int x) l₂)) l₃, ?_, rfl⟩
    simp only [expr, frun_bind, hs, hop, frun_exprTail_stop h2 hu]
    rfl

theorem frun_statement_lit {ts : Array LToken} {i n : Nat} {neg : Bool} {x : String}
    {r : List Token} (h : (KL ts).drop i = litKinds neg x ++ .semi :: r) :
    ∃ e, frun (statement ts (n + 1 + 1 + 1 + 1 + 1 + 1)) i = .ok (e, i + (litKinds neg x).length) ∧
      LitAt neg x e := by
  obtain ⟨e, he, hl⟩ := frun_expr_lit (n := n) h (Or.inl rfl)
  refine ⟨e, ?_, hl⟩
  obtain ⟨s, hs⟩ := frun_startPos ts i
  cases neg with
  | false =>
    have h' : (KL ts).drop i = .int x :: .semi :: r := h
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h' rfl
    simp only [statement, frun_bind, hs, hpk, htok, frun_peek2 h', plainStatement, he, frun_pure]
  | true =>
    have h' : (KL ts).drop i = .minus :: .int x :: .semi :: r := h
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h' rfl
    simp only [statement, frun_bind, hs, hpk, htok, frun_peek2 h', plainStatement, he, frun_pure]


theorem size_of_drop {ts : Array LToken} {i : Nat} {t : Token} {l : List Token}
    (h : (KL ts).drop i = t :: l) : i + (t :: l).length ≤ ts.size := by
  have := congrArg List.length h
  simp only [List.length_drop, KL, List.length_map, Array.length_toList, List.length_cons] at this ⊢
  omega

theorem frun_stmtList_lit {ts : Array LToken} {i n : Nat} {neg : Bool} {x : String}
    {r : List Token} (h : (KL ts).drop i = litKinds neg x ++ .semi :: .rbrace :: r) :
    ∃ e, frun (stmtList ts (n + 1 + 1 + 1 + 1 + 1 + 1 + 1)) i =
      .ok ([e], i + (litKinds neg x).length + 1) ∧ LitAt neg x e := by
  obtain ⟨e, he, hl⟩ := frun_statement_lit (n := n) h
  refine ⟨e, ?_, hl⟩
  have hs1 : (KL ts).drop (i + (litKinds neg x).length) = .semi :: .rbrace :: r := fdrop_add h
  have hs2 := fdrop_succ hs1
  have hsz := size_of_drop hs1
  obtain ⟨m, hm⟩ : ∃ m, ts.size = m + 1 + 1 := ⟨ts.size - 2, by simp at hsz; omega⟩
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  cases neg with
  | false =>
    have h2 : (KL ts).drop i = .int x :: (.semi :: .rbrace :: r) := h
    have HD1 : startsBlockInstr (.int x) = false := rfl
    have HD2 : startsExpr (.int x) = true := rfl
    have HD3 : startsBlockInstr .rbrace = false := rfl
    have HD4 : startsExpr .rbrace = false := rfl
    simp only [stmtList, frun_bind, Std.Legacy.Range.forIn_eq_forIn_range', hrs]
    rw [hm]
    simp only [List.range'_succ, frun_forIn_cons]
    have he' : frun (statement ts (n + 6)) i = _ := he
    simp [frun_bind, frun_peek h2, he', frun_accept_yes hs1, frun_peek hs2, frun_pure,
      liftE, processStmts, processStmts.go, HD1, HD2, HD3, HD4]
  | true =>
    have h2 : (KL ts).drop i = .minus :: (.int x :: .semi :: .rbrace :: r) := h
    have HD1 : startsBlockInstr .minus = false := rfl
    have HD2 : startsExpr .minus = true := rfl
    have HD3 : startsBlockInstr .rbrace = false := rfl
    have HD4 : startsExpr .rbrace = false := rfl
    simp only [stmtList, frun_bind, Std.Legacy.Range.forIn_eq_forIn_range', hrs]
    rw [hm]
    simp only [List.range'_succ, frun_forIn_cons]
    have he' : frun (statement ts (n + 6)) i = _ := he
    simp [frun_bind, frun_peek h2, he', frun_accept_yes hs1, frun_peek hs2, frun_pure,
      liftE, processStmts, processStmts.go, HD1, HD2, HD3, HD4]


/-- `() -> i32`, followed by anything. -/
theorem frun_funcType_unit {ts : Array LToken} {i : Nat} {r : List Token}
    (h : (KL ts).drop i = .lparen :: .rparen :: .arrow :: .ident "i32" :: r) :
    ∃ ft, frun (funcType ts) i = .ok (ft, i + 4) ∧ ft.params = [] ∧ ft.results = [.i32] := by
  obtain ⟨lt, he⟩ := frun_expect (w := "'('") h
  have h1 := fdrop_succ h
  obtain ⟨acc, hloop, hacc⟩ := params_loop [] #[] (i + 1) (List.range' 0 (ts.size + 1)) _
    (by simpa [paramsToks] using h1) (by simp)
  have h2 : (KL ts).drop (i + 1 + 1) = .arrow :: .ident "i32" :: r := fdrop_succ h1
  have h3 := fdrop_succ h2
  have hv := frun_valType (t := .i32) h3
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  have hacc' : acc.toList = [] := by simpa using hacc
  refine ⟨{ params := acc.toList, results := [SType.i32.full] }, ?_, hacc', rfl⟩
  simp only [paramsToks, List.length_nil, Nat.add_zero] at hloop
  rw [funcType_eq]
  simp only [frun_bind, he, Std.Legacy.Range.forIn_eq_forIn_range', hrs, hloop,
    frun_accept_yes h2, ↓reduceIte, resultType, frun_peek h3,
    show (Token.ident "i32" == Token.lparen) = false by decide, Bool.false_eq_true, hv, frun_pure]

/-- `name : t_0 () -> i32`, as `funDecl` reads it after `fn`. -/
theorem frun_funDecl_ref {ts : Array LToken} {i s : Nat} {name : String} {r : List Token}
    (h : (KL ts).drop i = .ident name :: .colon :: .ident "t_0" :: .lparen :: .rparen :: .arrow ::
      .ident "i32" :: r) :
    ∃ l₁ l₂ ft, frun (funDecl ts s) i =
        .ok ((⟨name, l₁⟩, some ⟨"t_0", l₂⟩, some ft, false), i + 7) ∧
      ft.params = [] ∧ ft.results = [.i32] := by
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

/-- The attribute `#[export = <bs>]` as parsed, with its locations. -/
def exportAttr (bs : List UInt8) (l₁ l₂ : Loc) : Attribute :=
  { name := "export", value := some (mkI (.string none bs) l₁), guard := none, span := l₂ }

/-- The tokens of `#[export = <bs>]`. -/
def attrKinds (bs : List UInt8) : List Token :=
  [.sharp, .lbracket, .ident "export", .equal, .string bs, .rbracket]

theorem frun_attributeP {ts : Array LToken} {i n : Nat} {bs : List UInt8} {r : List Token}
    (h : (KL ts).drop i = attrKinds bs ++ r) :
    ∃ l₁ l₂, frun (attributeP ts (n + 1 + 1 + 1)) i =
      .ok (exportAttr bs l₁ l₂, i + 6) := by
  have h0 : (KL ts).drop i = .sharp :: .lbracket :: .ident "export" :: .equal :: .string bs ::
      .rbracket :: r := h
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨_, he1⟩ := frun_expect (w := "'#'") h0
  have h1 := fdrop_succ h0
  obtain ⟨_, he2⟩ := frun_expect (w := "'['") h1
  have h2 := fdrop_succ h1
  obtain ⟨_, ha2, _⟩ := frun_advance h2
  have h3 := fdrop_succ h2
  have h4 := fdrop_succ h3
  obtain ⟨l₁, hex⟩ := frun_expr_leaf (n := n) (mp := 0) (dtop := false) h4 (Or.inr (Or.inl rfl))
    (d := .string none bs) (Or.inr ⟨bs, rfl, rfl⟩)
  have h5 := fdrop_succ h4
  obtain ⟨_, he5⟩ := frun_expect (w := "']'") h5
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1 + 1 + 1 + 1 + 1 + 1)
  refine ⟨l₁, sp, ?_⟩
  simp only [attributeP, frun_bind, hs, he1, he2, frun_peek h2, ha2, frun_accept_yes h3, ↓reduceIte,
    frun_map, hex, frun_peek h5, show (Token.rbracket == Token.comma) = false by decide,
    Bool.false_eq_true, he5, hsp, frun_pure]
  rfl


theorem frun_attrList_one {ts : Array LToken} {i n : Nat} {bs : List UInt8} {r : List Token}
    (h : (KL ts).drop i = attrKinds bs ++ .fn :: r) :
    ∃ l₁ l₂, frun (attrList ts (n + 1 + 1 + 1 + 1)) i =
      .ok ([exportAttr bs l₁ l₂], i + 6) := by
  have h0 : (KL ts).drop i = .sharp :: (.lbracket :: .ident "export" :: .equal :: .string bs ::
      .rbracket :: .fn :: r) := h
  obtain ⟨l₁, l₂, ha⟩ := frun_attributeP (n := n) h
  have h6 : (KL ts).drop (i + 6) = .fn :: r := fdrop_add (l := attrKinds bs) h
  have hsz := size_of_drop h6
  obtain ⟨m, hm⟩ : ∃ m, ts.size = m + 1 := ⟨ts.size - 1, by simp at hsz; omega⟩
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  refine ⟨l₁, l₂, ?_⟩
  simp only [attrList, frun_bind, Std.Legacy.Range.forIn_eq_forIn_range', hrs]
  rw [hm]
  simp only [List.range'_succ, frun_forIn_cons]
  have ha' : frun (attributeP ts (n + 3)) i = _ := ha
  simp [frun_bind, frun_map, frun_peek h0, ha', frun_peek h6, frun_pure]

/-- The tokens of a constant function field: `#[export = <bs>] fn <f>: t_0() -> i32 { lit; }`. -/
def fnKinds (bs : List UInt8) (f : String) (neg : Bool) (x : String) : List Token :=
  attrKinds bs ++ [.fn, .ident f, .colon, .ident "t_0", .lparen, .rparen, .arrow, .ident "i32",
    .lbrace] ++ litKinds neg x ++ [.semi, .rbrace]

/-- A parsed constant function field, located anywhere. -/
def FnAt (bs : List UInt8) (f : String) (neg : Bool) (x : String) (lf : Located (ModuleField Loc)) :
    Prop :=
  ∃ l₁ l₂ l₃ l₄ ft e, lf.desc = .func ⟨f, l₁⟩ (some ⟨"t_0", l₂⟩) (some ft) (none, [e])
      [exportAttr bs l₃ l₄] ∧
    ft.params = [] ∧ ft.results = [.i32] ∧ LitAt neg x e

theorem frun_definition_fn {ts : Array LToken} {i n s : Nat} {f : String}
    {neg : Bool} {x : String} {attrs : List Attribute} {r : List Token}
    (h : (KL ts).drop i = [.fn, .ident f, .colon, .ident "t_0", .lparen, .rparen, .arrow,
      .ident "i32", .lbrace] ++ litKinds neg x ++ .semi :: .rbrace :: r) (ha : attrs ≠ []) :
    ∃ l₁ l₂ ft e sp, frun (definition ts (n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) s attrs) i =
        .ok (⟨.func ⟨f, l₁⟩ (some ⟨"t_0", l₂⟩) (some ft) (none, [e]) attrs, sp⟩,
          i + 9 + (litKinds neg x).length + 2) ∧
      ft.params = [] ∧ ft.results = [.i32] ∧ LitAt neg x e := by
  have h0 : (KL ts).drop i = .fn :: (.ident f :: .colon :: .ident "t_0" :: .lparen :: .rparen ::
      .arrow :: .ident "i32" :: (.lbrace :: (litKinds neg x ++ .semi :: .rbrace :: r))) := by
    rw [h]; simp
  obtain ⟨ds, hds⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h0 rfl
  obtain ⟨lt', hadv, _⟩ := frun_advance h0
  obtain ⟨l₁, l₂, ft, hfd, hp, hr⟩ := frun_funDecl_ref (s := ds) (fdrop_succ h0)
  have hb : (KL ts).drop (i + 1 + 7) = .lbrace :: (litKinds neg x ++ .semi :: .rbrace :: r) :=
    fdrop_add (l := [.ident f, .colon, .ident "t_0", .lparen, .rparen, .arrow, .ident "i32"])
      (fdrop_succ h0)
  obtain ⟨_, he1⟩ := frun_expect (w := "'{'") hb
  have hb1 := fdrop_succ hb
  obtain ⟨e, hsl, hl⟩ := frun_stmtList_lit (n := n) hb1
  have hc : (KL ts).drop (i + 1 + 7 + 1 + (litKinds neg x).length + 1) = .rbrace :: r := by
    have := fdrop_add (l := litKinds neg x ++ [.semi]) (r := .rbrace :: r) (by simpa using hb1)
    simpa [Nat.add_assoc] using this
  obtain ⟨_, he2⟩ := frun_expect (w := "'}'") hc
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1 + 7 + 1 + (litKinds neg x).length + 1 + 1)
  have hne : attrs.isEmpty = false := by cases attrs <;> simp_all
  refine ⟨l₁, l₂, ft, e, sp, ?_, hp, hr, hl⟩
  have hend : i + 1 + 7 + 1 + (litKinds neg x).length + 1 + 1 = i + 9 + (litKinds neg x).length + 2 := by
    omega
  rw [← hend]
  have hsl' : frun (stmtList ts (n + 7)) (i + 1 + 7 + 1) = _ := hsl
  simp only [definition, frun_bind, hds, hpk, htok, hadv, hfd, frun_peek hb,
    show (Token.lbrace == Token.quote) = false by decide, Bool.false_eq_true, ↓reduceIte, frun_pure,
    he1, hsl', he2, hne, hsp]


theorem fnKinds_length (bs : List UInt8) (f : String) (neg : Bool) (x : String) :
    (fnKinds bs f neg x).length = 6 + 9 + (litKinds neg x).length + 2 := by
  simp [fnKinds, attrKinds]; omega

theorem frun_moduleField_fn {ts : Array LToken} {i k : Nat} {bs : List UInt8} {f : String}
    {neg : Bool} {x : String} {r : List Token} (h : (KL ts).drop i = fnKinds bs f neg x ++ r) :
    ∃ lf, frun (moduleField ts (k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) i =
      .ok (.plain lf, i + (fnKinds bs f neg x).length) ∧ FnAt bs f neg x lf := by
  have ha : (KL ts).drop i = attrKinds bs ++ .fn :: ([.ident f, .colon, .ident "t_0", .lparen,
      .rparen, .arrow, .ident "i32", .lbrace] ++ litKinds neg x ++ .semi :: .rbrace :: r) := by
    rw [h]; simp [fnKinds]
  have h0 : (KL ts).drop i = .sharp :: .lbracket :: .ident "export" :: (.equal :: .string bs ::
      .rbracket :: .fn :: ([.ident f, .colon, .ident "t_0", .lparen,
      .rparen, .arrow, .ident "i32", .lbrace] ++ litKinds neg x ++ .semi :: .rbrace :: r)) := by
    rw [ha]; rfl
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt2, hpk2, htok2⟩ := frun_tokAt (k := 2) h0 rfl
  obtain ⟨l₃, l₄, hal⟩ := frun_attrList_one (n := k + 1 + 1 + 1 + 1) ha
  have hd : (KL ts).drop (i + 6) = [.fn, .ident f, .colon, .ident "t_0", .lparen, .rparen, .arrow,
      .ident "i32", .lbrace] ++ litKinds neg x ++ .semi :: .rbrace :: r := by
    have := fdrop_add (l := attrKinds bs) ha
    simp only [attrKinds, List.length_cons, List.length_nil] at this
    rw [this]; simp
  obtain ⟨l₁, l₂, ft, e, sp, hdef, hp, hr, hl⟩ :=
    frun_definition_fn (n := k) (s := s) (attrs := [exportAttr bs l₃ l₄]) hd (by simp)
  refine ⟨⟨.func ⟨f, l₁⟩ (some ⟨"t_0", l₂⟩) (some ft) (none, [e]) [exportAttr bs l₃ l₄], sp⟩, ?_,
    ⟨l₁, l₂, l₃, l₄, ft, e, rfl, hp, hr, hl⟩⟩
  have hlen : i + 6 + 9 + (litKinds neg x).length + 2 = i + (fnKinds bs f neg x).length := by
    rw [fnKinds_length]; omega
  have hal' : frun (attrList ts (k + 8)) i = _ := hal
  have hdef' : frun (definition ts (k + 8) s [exportAttr bs l₃ l₄]) (i + 6) = _ := hdef
  simp only [moduleField, frun_bind, hs, frun_peek h0, frun_peek2 h0, hpk2, htok2, hal', hdef',
    frun_pure, hlen]


/-- The final subtype of a function type, without supertype or descriptors. -/
def funcSub (ft : FuncType) : SubType :=
  { typ := .func ft, supertype := none, final := true, descriptor := none, describes := none }

/-- A parsed `type t_0 = fn() -> i32;`, located anywhere. -/
def TypeAt (lf : Located (ModuleField Loc)) : Prop :=
  ∃ l₁ l₂ ft, lf.desc = .type_ [⟨(⟨"t_0", l₁⟩, funcSub ft), l₂⟩] ∧ ft.params = [] ∧
    ft.results = [.i32]

theorem frun_moduleField_type {ts : Array LToken} {i k : Nat} {r : List Token}
    (h : (KL ts).drop i = typeKinds ++ r) :
    ∃ lf, frun (moduleField ts (k + 1)) i = .ok (.plain lf, i + 9) ∧ TypeAt lf := by
  have h0 : (KL ts).drop i = .type_ :: .ident "t_0" :: .equal :: .fn :: .lparen :: .rparen ::
      .arrow :: .ident "i32" :: .semi :: r := h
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
    have := fdrop_add (l := [.lparen, .rparen, .arrow, .ident "i32"]) (r := .semi :: r) h4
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


/-- A function field's parameters: export name bytes, function name, sign and digits. -/
structure FSpec where
  bs : List UInt8
  f : String
  neg : Bool
  x : String

def FSpec.kinds (c : FSpec) : List Token := fnKinds c.bs c.f c.neg c.x

theorem fields_loop_fn {ts : Array LToken} {k : Nat} : ∀ (cs : List FSpec) (acc : Array RawField)
    (i : Nat) (L : List Nat), (KL ts).drop i = cs.flatMap FSpec.kinds ++ [.eof] →
    cs.length < L.length →
    ∃ acc' j, frun (forIn L acc (flBody ts (k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1))) i =
        .ok (acc', j) ∧ (KL ts).drop j = [.eof] ∧ ∃ lfs : List (Located (ModuleField Loc)),
      acc'.toList = acc.toList ++ lfs.map RawField.plain ∧
      All2 (fun c lf => FnAt c.bs c.f c.neg c.x lf) cs lfs
  | [], acc, i, a :: L, h, _ => by
    simp only [List.flatMap_nil, List.nil_append] at h
    refine ⟨acc, i, ?_, h, [], by simp, .nil⟩
    rw [frun_forIn_cons]
    simp [flBody, frun_bind, frun_peek h, startsField?, frun_pure]
  | c :: cs, acc, i, a :: L, h, hl => by
    have h' : (KL ts).drop i = fnKinds c.bs c.f c.neg c.x ++ (cs.flatMap FSpec.kinds ++ [.eof]) := by
      simp [FSpec.kinds, h]
    have h0 : (KL ts).drop i = .sharp :: ((fnKinds c.bs c.f c.neg c.x).tail ++
        (cs.flatMap FSpec.kinds ++ [.eof])) := by rw [h']; rfl
    obtain ⟨lf, hmf, hv⟩ := frun_moduleField_fn (k := k) h'
    obtain ⟨acc', j, hrec, hj, lfs, hacc, hall⟩ := fields_loop_fn (k := k) cs (acc.push (.plain lf))
      (i + (fnKinds c.bs c.f c.neg c.x).length) L (fdrop_add h') (by simp at hl ⊢; omega)
    refine ⟨acc', j, ?_, hj, lf :: lfs, by rw [hacc]; simp, .cons hv hall⟩
    rw [frun_forIn_cons]
    simp only [flBody, frun_bind, frun_peek h0, show (Token.sharp == Token.semi) = false by decide,
      Bool.false_eq_true, ↓reduceIte, show startsField? Token.sharp = true by decide, hmf, frun_pure,
      hrec]

theorem kinds_length_ge : ∀ cs : List FSpec, cs.length ≤ (cs.flatMap FSpec.kinds).length
  | [] => by simp
  | c :: cs => by
    have := kinds_length_ge cs
    simp only [List.flatMap_cons, List.length_append, List.length_cons, FSpec.kinds,
      fnKinds_length]
    omega

/-- **Token-only parse of the list template**, for any locations. -/
theorem parseTokens_fns {ts : Array LToken} {cs : List FSpec}
    (h : KL ts = typeKinds ++ cs.flatMap FSpec.kinds ++ [.eof]) :
    ∃ tf lfs, parseTokens ts = .ok (tf :: lfs) ∧ TypeAt tf ∧
      All2 (fun c lf => FnAt c.bs c.f c.neg c.x lf) cs lfs := by
  have hlen : cs.length + 1 < ts.size + 1 := by
    have h1 := congrArg List.length h
    simp only [KL, List.length_map, Array.length_toList, List.length_append,
      typeKinds, List.length_cons, List.length_nil] at h1
    have := kinds_length_ge cs
    omega
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  have h0 : (KL ts).drop 0 = typeKinds ++ (cs.flatMap FSpec.kinds ++ [.eof]) := by simp [h]
  have h0' : (KL ts).drop 0 = .type_ :: (typeKinds.tail ++ (cs.flatMap FSpec.kinds ++ [.eof])) := by
    rw [h0]; rfl
  obtain ⟨tf, htf, htv⟩ := frun_moduleField_type (k := 64 * ts.size + 62) h0
  have h9 : (KL ts).drop (0 + 9) = cs.flatMap FSpec.kinds ++ [.eof] := fdrop_add (l := typeKinds) h0
  obtain ⟨acc', j, hloop, hj, lfs, hacc, hall⟩ := fields_loop_fn (ts := ts) (k := 64 * ts.size + 54)
    cs (#[RawField.plain tf]) (0 + 9) (List.range' 1 ts.size) h9 (by simp; omega)
  obtain ⟨lt, he⟩ := frun_expect (w := "a module field or the end of the file") hj
  refine ⟨tf, lfs, ?_, htv, hall⟩
  have hfl : 64 * (ts.size + 1) = 64 * ts.size + 62 + 1 + 1 := by omega
  have hk : 64 * ts.size + 54 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 64 * ts.size + 62 + 1 := by omega
  rw [hk] at hloop
  have hrun : frun (parseModule ts) 0 = .ok (tf :: lfs, j + 1) := by
    simp only [parseModule, frun_bind, hfl, fieldList_eq, Std.Legacy.Range.forIn_eq_forIn_range',
      hrs, range_cons, frun_forIn_cons]
    simp only [flBody, frun_bind, frun_peek h0', show (Token.type_ == Token.semi) = false by decide,
      Bool.false_eq_true, ↓reduceIte, show startsField? Token.type_ = true by decide, htf, frun_pure,
      List.push_toArray, List.nil_append]
    have hm : [RawField.plain tf] ++ lfs.map RawField.plain = (tf :: lfs).map RawField.plain := rfl
    simp only [hloop, liftE, hacc, hm, lowerFields, lowerFields_go_plain,
      List.reverse_nil, List.nil_append, he, frun_pure]
  show (parseModule ts).run' 0 = _
  have : (parseModule ts).run' 0 = (frun (parseModule ts) 0).map Prod.fst := rfl
  rw [this, hrun]; rfl


theorem reloc_type {tf : Located (ModuleField Loc)} (h : TypeAt tf) :
    relocLocatedField Loc.dummy tf = Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType))]) := by
  obtain ⟨l₁, l₂, ⟨ps, rs⟩, hd, hp, hr⟩ := h
  obtain ⟨d, l⟩ := tf
  simp only at hd hp hr
  subst hd hp hr
  rw [typeName_zero]
  rfl

/-- The token-level parameters of entry `(p, i)` of the list. -/
def specOf (p : String × BitVec 32) (i : Nat) : FSpec :=
  ⟨p.1.toUTF8.toList, Convert.funcName i, decide (p.2.toInt < 0), toString p.2.toInt.natAbs⟩

theorem reloc_lit {neg : Bool} {x : String} {e : Instr Loc} (h : LitAt neg x e) :
    relocInstr Loc.dummy e = signed neg (.int x) := by
  rw [h]; cases neg <;> rfl

theorem reloc_fn {p : String × BitVec 32} {i : Nat} {lf : Located (ModuleField Loc)}
    (h : FnAt (specOf p i).bs (specOf p i).f (specOf p i).neg (specOf p i).x lf) :
    relocLocatedField Loc.dummy lf = constFnField i (Convert.intLit .i32 p.2) p.1 := by
  obtain ⟨l₁, l₂, l₃, l₄, ⟨ps, rs⟩, e, hd, hp, hr, hl⟩ := h
  obtain ⟨d, l⟩ := lf
  simp only at hd hp hr
  subst hd hp hr
  rw [Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.intLit_i32_signed]
  unfold constFnField
  rw [typeName_zero, show decide (p.2.toInt < 0) = (specOf p i).neg from rfl,
    show toString p.2.toInt.natAbs = (specOf p i).x from rfl, ← reloc_lit hl]
  rfl

theorem reloc_all {α : Type} (g : α → FSpec) (out : α → Located (ModuleField Loc))
    (hg : ∀ a lf, FnAt (g a).bs (g a).f (g a).neg (g a).x lf → relocLocatedField Loc.dummy lf = out a) :
    ∀ (as : List α) (lfs : List (Located (ModuleField Loc))),
      All2 (fun c lf => FnAt c.bs c.f c.neg c.x lf) (as.map g) lfs →
      relocLocatedFields Loc.dummy lfs = as.map out
  | [], [], _ => rfl
  | a :: as, lf :: lfs, h => by
    cases h with
    | cons h1 h2 =>
      simp only [relocLocatedFields, List.map_cons, hg a lf h1, reloc_all g out hg as lfs h2]

theorem fieldKinds_eq (i : Nat) (name : String) (b : BitVec 32) :
    fieldKinds i name b = (specOf (name, b) i).kinds := by
  by_cases hb : b.toInt < 0 <;>
    simp [fieldKinds, FSpec.kinds, specOf, fnKinds, attrKinds, litKinds, hb]

theorem manyKinds_eq (fs : List (String × BitVec 32)) :
    manyKinds fs = typeKinds ++ (fs.zipIdx.map fun (p, i) => specOf p i).flatMap FSpec.kinds ++
      [.eof] := by
  simp only [manyKinds, List.flatMap_map]
  congr 2
  apply List.flatMap_congr
  rintro ⟨p, i⟩ -
  exact fieldKinds_eq i p.1 p.2

/-- **One field, explicit fuel, any suffix and locations**: from token position `j`, the field
tokens of function `i` parse at `moduleField` fuel `k + 9` to `constFnField i (intLit b) name`,
up to locations. -/
theorem moduleField_fieldKinds {ts : Array LToken} {j k i : Nat} {name : String} {b : BitVec 32}
    {r : List Token} (h : (ts.toList.map (·.tok)).drop j = fieldKinds i name b ++ r) :
    ∃ lf, (moduleField ts (k + 9)).run j = .ok (.plain lf, j + (fieldKinds i name b).length) ∧
      relocLocatedField Loc.dummy lf = constFnField i (Convert.intLit .i32 b) name := by
  rw [fieldKinds_eq] at h ⊢
  obtain ⟨lf, hmf, hv⟩ := frun_moduleField_fn (k := k) h
  exact ⟨lf, hmf, reloc_fn (p := (name, b)) hv⟩

theorem parseTokens_many {ts : Array LToken} {fs : List (String × BitVec 32)}
    (h : ts.toList.map (·.tok) = manyKinds fs) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = manyConstAst fs := by
  rw [manyKinds_eq] at h
  obtain ⟨tf, lfs, hp, ht, hall⟩ := parseTokens_fns (ts := ts) h
  refine ⟨tf :: lfs, hp, ?_⟩
  simp only [relocModule, relocLocatedFields, reloc_type ht, manyConstAst]
  congr 1
  exact reloc_all (fun (q : (String × BitVec 32) × Nat) => specOf q.1 q.2)
    (fun q => constFnField q.2 (Convert.intLit .i32 q.1.2) q.1.1)
    (fun q lf hf => reloc_fn hf) _ lfs hall

theorem parseTokens_many_sameUpToLoc {ts : Array LToken} {fs : List (String × BitVec 32)}
    (h : ts.toList.map (·.tok) = manyKinds fs) :
    ∃ p, parseTokens ts = .ok p ∧ SameUpToLoc p (manyConstAst fs) := by
  obtain ⟨p, hp, hr⟩ := parseTokens_many h
  exact ⟨p, hp, (sameUpToLoc_iff Loc.dummy).mpr (by rw [← hr, relocModule_relocModule])⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse