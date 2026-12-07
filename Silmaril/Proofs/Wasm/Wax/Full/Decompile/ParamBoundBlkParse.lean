module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBlkParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundBodyParse
public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse.Thms
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: the two-parameter `run` module around any `stmtList` body -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundBlkParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBlkParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BodyModuleParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundBodyParse

theorem frun_definition_list {ts : Array LToken} {i b j n s ds : Nat}
    {attrs : List Attribute} {name : Ident} {typ : Option Ident} {sign : Option FuncType}
    {es : List (Instr Loc)} {r₀ r₁ r : List Token} (h₀ : (KL ts).drop i = .fn :: r₀)
    (hds : frun (startPos ts) i = .ok (ds, i))
    (hfd : frun (funDecl ts ds) (i + 1) = .ok ((name, typ, sign, false), b))
    (hb : (KL ts).drop b = .lbrace :: r₁) (hsl : frun (stmtList ts (n + 1)) (b + 1) = .ok (es, j))
    (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ sp, frun (definition ts (n + 2) s attrs) i =
      .ok (⟨.func name typ sign (none, es) attrs, sp⟩, j + 1) := by
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h₀ rfl
  obtain ⟨_, hadv, _⟩ := frun_advance h₀
  obtain ⟨_, he1⟩ := frun_expect (w := "'{'") hb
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

theorem frun_moduleField_boundT_list {ts : Array LToken} {i n j : Nat} {bs : List UInt8}
    {f tn : String} {T : SType} {es : List (Instr Loc)} {r₀ r : List Token}
    (h : (KL ts).drop i = attrKinds bs ++ .fn :: .ident f :: (hdTailT tn T ++ .lbrace :: r₀))
    (hsl : frun (stmtList ts (n + 3)) (i + 22) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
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
  obtain ⟨sp, hdef⟩ := frun_definition_list (n := n + 2) (s := s)
    (attrs := [exportAttr bs l₃ l₄]) hd hds hfd hb hsl hr
  refine ⟨_, ?_, l₁, l₂, l₃, l₄, ft, sp, rfl, hp, hrr⟩
  have hal' : frun (attrList ts (n + 4)) i = _ := hal
  have hdef' : frun (definition ts (n + 4) s [exportAttr bs l₃ l₄]) (i + 6) = _ := hdef
  simp only [moduleField, frun_bind, hs0, frun_peek h0, frun_peek2 h0, hpk2, htok2, hal', hdef',
    frun_pure]

theorem parseTokens_bound_list {ts : Array LToken} {t : Silmaril.Wasm.IntType} {body : List Token}
    {es : List (Instr Loc)}
    (hsl : frun (stmtList ts (64 * ts.size + 61)) 34 = .ok (es, 34 + body.length))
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
  obtain ⟨FF, hff, hFF⟩ := frun_moduleField_boundT_list (n := 64 * ts.size + 58) (i := 0 + 12)
    (f := Convert.funcName 0) (tn := "t_0") h12 (by simpa using hsl) hj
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

theorem parseTokens_boundList {ts : Array LToken} {t : Silmaril.Wasm.IntType} {body : List Token}
    {ws : List (Instr Loc)} {d : Nat} (hs : BoundListFrom ts body ws d) (hd : d ≤ 64 * ts.size + 60)
    (h : ts.toList.map (·.tok) = boundModKinds t body) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = boundModuleAst t ws := by
  have hsz : 2 ≤ ts.size := by
    have h1 := congrArg List.length h
    simp only [List.length_map, Array.length_toList, boundModKinds, boundPrefixKinds,
      List.length_append, List.length_cons, List.length_nil] at h1
    omega
  obtain ⟨es, hes, hw⟩ := hs (64 * ts.size + 60) (by omega)
  obtain ⟨TF, FF, hp, ⟨l₀, l₁, l₂, sp, rfl⟩, ⟨m₁, m₂, m₃, m₄, ft, sp', rfl, hpv, hr⟩⟩ :=
    parseTokens_bound_list hes h
  refine ⟨_, hp, ?_⟩
  simp only [relocModule, relocLocatedFields, relocLocatedField, relocField, Option.map_some,
    reloc_ft hpv hr]
  simp only [relocRecType, List.map_cons, List.map_nil, relocSubType, funcSub, relocCompType,
    relocFuncType, relocInstrs_eq_map, hw, boundModuleAst]
  rw [typeName_zero]
  cases t <;> rfl


theorem boundList_of_blks {ts : Array LToken} {body : List Token} {ws : List (Instr Loc)} {d : Nat}
    (hs : BoundBlksFrom ts body ws d) (hr : (KL ts).drop (34 + body.length) = [.rbrace, .eof]) :
    BoundListFrom ts body ws d := by
  intro n hn
  obtain ⟨es, bs, hb, hw⟩ := hs n hn
  exact ⟨es, StmtBlockParse.stmtList_blk hb hr, hw⟩

theorem drop_body_end {ts : Array LToken} {t : Silmaril.Wasm.IntType} {body : List Token}
    (h : ts.toList.map (·.tok) = boundModKinds t body) :
    (KL ts).drop (34 + body.length) = [.rbrace, .eof] := by
  have h0 : (KL ts).drop 0 = (typeTreeKinds (sty t) ++ (attrKinds "run".toUTF8.toList ++
      .fn :: .ident (Convert.funcName 0) :: (hdTail (sty t) ++ .lbrace :: body))) ++
      [.rbrace, .eof] := by
    simp only [List.drop_zero]; rw [show KL ts = _ from h, boundModKinds_eq]; simp
  have := fdrop_add h0
  have e : 0 + (typeTreeKinds (sty t) ++ (attrKinds "run".toUTF8.toList ++
      .fn :: .ident (Convert.funcName 0) :: (hdTail (sty t) ++ .lbrace :: body))).length =
      34 + body.length := by
    simp only [typeTreeKinds, attrKinds, List.length_append, List.length_cons, List.length_nil,
      hdTail_length]
    omega
  rwa [e] at this

theorem parseTokens_boundBlk {ts : Array LToken} {t : Silmaril.Wasm.IntType} {body : List Token}
    {ws : List (Instr Loc)} {d : Nat} (hs : BoundBlksFrom ts body ws d)
    (hd : d ≤ 64 * ts.size + 60) (h : ts.toList.map (·.tok) = boundModKinds t body) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = boundModuleAst t ws :=
  parseTokens_boundList (boundList_of_blks hs (drop_body_end h)) hd h

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundBlkParse
