module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BodyModuleParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstModuleParse
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: the braced function body and definition around a general statement run

* `frun_definition_body`: production `definition` reads `fn`, any `funDecl` header, `{`, a whole
  `StmtSeq` and `}`.
* `frun_moduleField_body`: the same under one `#[export = …]` attribute, with the constant header
  `f: t_0() -> T`.
* `parseTokens_stmtBody`: the whole `run` module with any `StmtSeq` body, up to locations.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BodyModuleParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse
open Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstModuleParse

/-- **Definition**: `fn`, any non-exact `funDecl` header, then a braced `StmtSeq` body. -/
theorem frun_definition_body {ts : Array LToken} {i b j n s ds : Nat}
    {attrs : List Attribute} {name : Ident} {typ : Option Ident} {sign : Option FuncType}
    {es : List (Instr Loc)} {r₀ r₁ r : List Token} (h₀ : (KL ts).drop i = .fn :: r₀)
    (hds : frun (startPos ts) i = .ok (ds, i))
    (hfd : frun (funDecl ts ds) (i + 1) = .ok ((name, typ, sign, false), b))
    (hb : (KL ts).drop b = .lbrace :: r₁) (hs : StmtSeq ts n (b + 1) es j)
    (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ sp, frun (definition ts (n + 2) s attrs) i =
      .ok (⟨.func name typ sign (none, es) attrs, sp⟩, j + 1) := by
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h₀ rfl
  obtain ⟨_, hadv, _⟩ := frun_advance h₀
  obtain ⟨_, he1⟩ := frun_expect (w := "'{'") hb
  have hsl := stmtList_seq hs hr
  obtain ⟨_, he2⟩ := frun_expect (w := "'}'") hr
  obtain ⟨sp1, h1⟩ := frun_spanFrom ts ds (j + 1)
  obtain ⟨sp2, h2⟩ := frun_spanFrom ts s (j + 1)
  cases hA : attrs.isEmpty
  · refine ⟨sp2, ?_⟩
    simp only [definition, frun_bind, hds, hpk, htok, hadv, hfd, frun_peek hb,
      show (Token.lbrace == Token.quote) = false by decide, Bool.false_eq_true, ↓reduceIte,
      frun_pure, he1, hsl, he2, hA, h2]
  · refine ⟨sp1, ?_⟩
    simp only [definition, frun_bind, hds, hpk, htok, hadv, hfd, frun_peek hb,
      show (Token.lbrace == Token.quote) = false by decide, Bool.false_eq_true, ↓reduceIte,
      frun_pure, he1, hsl, he2, hA, h1]

/-- A parsed exported `run`-style function field with body `es`, located anywhere. -/
def FnBodyAt (bs : List UInt8) (f : String) (st : SType) (es : List (Instr Loc))
    (lf : Located (ModuleField Loc)) : Prop :=
  ∃ l₁ l₂ l₃ l₄ ft, lf.desc = .func ⟨f, l₁⟩ (some ⟨"t_0", l₂⟩) (some ft) (none, es)
      [exportAttr bs l₃ l₄] ∧ ft.params = [] ∧ ft.results = [st.full]

/-- **Function field**: `#[export = bs] fn f: t_0() -> T {`, a `StmtSeq` body, then `}`. -/
theorem frun_moduleField_body {ts : Array LToken} {i n j : Nat} {bs : List UInt8} {f : String}
    {st : SType} {es : List (Instr Loc)} {r₀ r : List Token}
    (h : (KL ts).drop i = attrKinds bs ++ headKinds f st ++ r₀)
    (hs : StmtSeq ts (n + 2) (i + 15) es j) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ lf, frun (moduleField ts (n + 5)) i = .ok (.plain lf, j + 1) ∧ FnBodyAt bs f st es lf := by
  have ha : (KL ts).drop i = attrKinds bs ++ .fn :: ((headKinds f st).tail ++ r₀) := by
    rw [h]; simp [headKinds]
  have h0 : (KL ts).drop i = .sharp :: .lbracket :: .ident "export" :: (.equal :: .string bs ::
      .rbracket :: .fn :: ((headKinds f st).tail ++ r₀)) := by
    rw [ha]; rfl
  obtain ⟨s, hs0⟩ := frun_startPos ts i
  obtain ⟨lt2, hpk2, htok2⟩ := frun_tokAt (k := 2) h0 rfl
  obtain ⟨l₃, l₄, hal⟩ := frun_attrList_one (n := n) ha
  have hd : (KL ts).drop (i + 6) = .fn :: (.ident f :: .colon :: .ident "t_0" :: .lparen ::
      .rparen :: .arrow :: .ident st.name :: .lbrace :: r₀) := by
    have := fdrop_add (l := attrKinds bs) ha
    simp only [attrKinds, List.length_cons, List.length_nil] at this
    rw [this]; simp [headKinds]
  obtain ⟨ds, hds⟩ := frun_startPos ts (i + 6)
  obtain ⟨l₁, l₂, ft, hfd, hp, hrr⟩ := frun_funDecl_ref (s := ds) (fdrop_succ hd)
  have hb : (KL ts).drop (i + 6 + 1 + 7) = .lbrace :: r₀ :=
    fdrop_add (l := [.ident f, .colon, .ident "t_0", .lparen, .rparen, .arrow, .ident st.name])
      (fdrop_succ hd)
  obtain ⟨sp, hdef⟩ := frun_definition_body (n := n + 2) (s := s)
    (attrs := [exportAttr bs l₃ l₄]) hd hds hfd hb hs hr
  refine ⟨⟨.func ⟨f, l₁⟩ (some ⟨"t_0", l₂⟩) (some ft) (none, es) [exportAttr bs l₃ l₄], sp⟩, ?_,
    ⟨l₁, l₂, l₃, l₄, ft, rfl, hp, hrr⟩⟩
  have hal' : frun (attrList ts (n + 4)) i = _ := hal
  have hdef' : frun (definition ts (n + 4) s [exportAttr bs l₃ l₄]) (i + 6) = _ := hdef
  simp only [moduleField, frun_bind, hs0, frun_peek h0, frun_peek2 h0, hpk2, htok2, hal', hdef',
    frun_pure]

theorem stmtModKinds_eq (st : SType) (body : List Token) :
    stmtModKinds st.name body =
      ConstModuleParse.typeKinds st ++ (attrKinds "run".toUTF8.toList ++ headKinds "f_0" st ++
        (body ++ [.rbrace, .eof])) := by
  simp [stmtModKinds, numPrefixKinds, ConstModuleParse.typeKinds, attrKinds, headKinds]

/-- **Token-level parse of the `run` module with a statement body**, at any locations. -/
theorem parseTokens_body {ts : Array LToken} {st : SType} {body : List Token}
    {es : List (Instr Loc)}
    (hs : StmtSeq ts (64 * ts.size + 60) 24 es (24 + body.length))
    (h : KL ts = stmtModKinds st.name body) :
    ∃ tf lf, parseTokens ts = .ok [tf, lf] ∧ TypeAt st tf ∧
      FnBodyAt "run".toUTF8.toList "f_0" st es lf := by
  rw [stmtModKinds_eq] at h
  have h0 : (KL ts).drop 0 = ConstModuleParse.typeKinds st ++ (attrKinds "run".toUTF8.toList ++
      headKinds "f_0" st ++ (body ++ [.rbrace, .eof])) := by simp [h]
  have h0' : (KL ts).drop 0 = .type_ :: ((ConstModuleParse.typeKinds st).tail ++ (attrKinds "run".toUTF8.toList ++
      headKinds "f_0" st ++ (body ++ [.rbrace, .eof]))) := by rw [h0]; rfl
  have hsz : 2 ≤ ts.size := by
    have h1 := congrArg List.length h
    simp only [KL, List.length_map, Array.length_toList, List.length_append, ConstModuleParse.typeKinds,
      List.length_cons, List.length_nil] at h1
    omega
  obtain ⟨m, hm⟩ : ∃ m, ts.size = m + 1 + 1 := ⟨ts.size - 2, by omega⟩
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  obtain ⟨tf, htf, htv⟩ := frun_moduleField_type (k := 64 * ts.size + 62) h0
  have h9 : (KL ts).drop (0 + 9) = attrKinds "run".toUTF8.toList ++ headKinds "f_0" st ++
      (body ++ [.rbrace, .eof]) := fdrop_add (l := ConstModuleParse.typeKinds st) h0
  have h9' : (KL ts).drop (0 + 9) = .sharp :: ((attrKinds "run".toUTF8.toList).tail ++
      headKinds "f_0" st ++ (body ++ [.rbrace, .eof])) := by rw [h9]; rfl
  have hj : (KL ts).drop (24 + body.length) = [.rbrace, .eof] := by
    have := fdrop_add (l := attrKinds "run".toUTF8.toList ++ headKinds "f_0" st ++ body)
      (r := [.rbrace, .eof]) (by rw [h9]; simp)
    have e : 0 + 9 + (attrKinds "run".toUTF8.toList ++ headKinds "f_0" st ++ body).length =
        24 + body.length := by
      simp only [attrKinds, headKinds, List.length_append, List.length_cons, List.length_nil]
      omega
    rwa [e] at this
  obtain ⟨lf, hlf, hlv⟩ := frun_moduleField_body (n := 64 * ts.size + 58) (by simpa using h9)
    hs hj
  have he : (KL ts).drop (24 + body.length + 1) = [.eof] := fdrop_succ hj
  obtain ⟨lt, hex⟩ := frun_expect (w := "a module field or the end of the file") he
  refine ⟨tf, lf, ?_, htv, hlv⟩
  have hfl : 64 * (ts.size + 1) = 64 * ts.size + 62 + 1 + 1 := by omega
  have hrun : frun (parseModule ts) 0 = .ok ([tf, lf], 24 + body.length + 1 + 1) := by
    simp only [parseModule, frun_bind, hfl, fieldList_eq, Std.Legacy.Range.forIn_eq_forIn_range',
      hrs]
    rw [show List.range' 0 (ts.size + 1) = 0 :: 1 :: 2 :: List.range' 3 m by
      rw [hm]; simp [List.range'_succ]]
    simp only [frun_forIn_cons]
    simp only [Nat.zero_add] at htf h9'
    have htf' : frun (moduleField ts (64 * ts.size + 63)) 0 = _ := htf
    have hlf' : frun (moduleField ts (64 * ts.size + 63)) 9 = _ := hlf
    generalize 24 + body.length + 1 = j at hlf' he hex ⊢
    simp [flBody, frun_bind, frun_map, frun_peek h0', frun_peek h9', frun_peek he, htf', hlf',
      frun_pure, startsField?, liftE, lowerFields, lowerFields.go, hex]
  show (parseModule ts).run' 0 = _
  have : (parseModule ts).run' 0 = (frun (parseModule ts) 0).map Prod.fst := rfl
  rw [this, hrun]; rfl

theorem relocInstrs_eq_map (l : Loc) : ∀ es : List (Instr Loc),
    relocInstrs l es = es.map (relocInstr l)
  | [] => by simp [relocInstrs]
  | e :: es => by simp [relocInstrs, relocInstrs_eq_map l es]

theorem reloc_body {st : SType} {es : List (Instr Loc)} {tf lf : Located (ModuleField Loc)}
    (ht : TypeAt st tf) (hf : FnBodyAt "run".toUTF8.toList "f_0" st es lf) :
    relocModule Loc.dummy [tf, lf] = bodyModuleAst st.full (es.map (relocInstr Loc.dummy)) := by
  obtain ⟨l₁, l₂, ⟨ps, rs⟩, hd, hp, hr⟩ := ht
  obtain ⟨d, l⟩ := tf
  simp only at hd hp hr
  subst hd hp hr
  obtain ⟨m₁, m₂, m₃, m₄, ⟨ps', rs'⟩, hd', hp', hr'⟩ := hf
  obtain ⟨d', l'⟩ := lf
  simp only at hd' hp' hr'
  subst hd' hp' hr'
  unfold bodyModuleAst
  rw [typeName_zero, funcName_zero, ← relocInstrs_eq_map]
  simp only [relocModule, relocLocatedFields]
  cases st <;> rfl

/-- **The `run` module with a statement body parses back, up to locations.** -/
theorem parseTokens_stmtBody {ts : Array LToken} {st : SType} {body : List Token}
    {ws : List (Instr Loc)} {d : Nat} (hs : BodyStmtsFrom ts body ws d) (hd : d ≤ 64 * ts.size + 60)
    (h : ts.toList.map (·.tok) = stmtModKinds st.name body) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = bodyModuleAst st.full ws := by
  have hsz : 2 ≤ ts.size := by
    have h1 := congrArg List.length h
    simp only [List.length_map, Array.length_toList, stmtModKinds, numPrefixKinds,
      List.length_append, List.length_cons, List.length_nil] at h1
    omega
  obtain ⟨es, hes, hw⟩ := hs (64 * ts.size + 60) (by omega)
  obtain ⟨tf, lf, hp, ht, hf⟩ := parseTokens_body hes h
  exact ⟨_, hp, by rw [reloc_body ht hf, hw]⟩

/-- Call statements before `}` form a `StmtSeq` at every statement fuel `m + 7`. -/
theorem stmtSeq_calls {ts : Array LToken} {m : Nat} :
    ∀ (cs : List CallSpec) (i : Nat) (r : List Token),
      (KL ts).drop i = callStmtKinds cs ++ .rbrace :: r →
      ∃ es, StmtSeq ts (m + 7) i es (i + (callStmtKinds cs).length) ∧
        es.map (relocInstr Loc.dummy) = cs.map callWax
  | [], i, _, _ => ⟨[], by simp [callStmtKinds]; rfl, rfl⟩
  | (f, x, xs) :: cs, i, r, h => by
    have h' : (KL ts).drop i = .ident f :: .lparen ::
        (ArgListParse.identArgKinds (x :: xs) ++ .rparen :: .semi ::
          (callStmtKinds cs ++ .rbrace :: r)) := by
      simpa [callStmtKinds] using h
    obtain ⟨e, he, hre⟩ := ArgListParse.expr_call_idents (m := m) (mp := 0) h'
      (Or.inl (by simp))
    have hq : (KL ts).drop (i + 2 + (ArgListParse.identArgKinds (x :: xs)).length + 1) =
        .semi :: (callStmtKinds cs ++ .rbrace :: r) := by
      have := fdrop_add (l := ArgListParse.identArgKinds (x :: xs) ++ [.rparen])
        (r := .semi :: (callStmtKinds cs ++ .rbrace :: r)) (by rw [fdrop_succ (fdrop_succ h')]; simp)
      simpa [Nat.add_assoc] using this
    obtain ⟨es, hs, hes⟩ := stmtSeq_calls cs _ r (fdrop_succ hq)
    have hlen : i + 2 + (ArgListParse.identArgKinds (x :: xs)).length + 1 + 1 +
        (callStmtKinds cs).length = i + (callStmtKinds ((f, x, xs) :: cs)).length := by
      simp [callStmtKinds]; omega
    refine ⟨e :: es, ?_, by simp [hes, hre, callWax]⟩
    rw [← hlen]
    exact stmtSeq_cons_ident h' (by simp) rfl he (Or.inr rfl) (by omega) hq hs

/-- **A non-singleton family**: the `run` module whose body is any list of call statements
`f(x, …); …` parses back to `bodyModuleAst T (cs.map callWax)`, up to locations. -/
theorem parseTokens_callBody {ts : Array LToken} {st : SType} (cs : List CallSpec)
    (h : ts.toList.map (·.tok) = stmtModKinds st.name (callStmtKinds cs)) :
    ∃ p, parseTokens ts = .ok p ∧
      relocModule Loc.dummy p = bodyModuleAst st.full (cs.map callWax) := by
  refine parseTokens_stmtBody (d := 7) (fun n hn => ?_) (by omega) h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have h24 : (KL ts).drop 24 = callStmtKinds cs ++ .rbrace :: [.eof] := by
    have h' : KL ts = numPrefixKinds st.name ++ (callStmtKinds cs ++ [.rbrace, .eof]) := by
      simpa [KL, stmtModKinds] using h
    rw [h']
    simp [numPrefixKinds]
  exact stmtSeq_calls cs 24 _ h24

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BodyModuleParse
