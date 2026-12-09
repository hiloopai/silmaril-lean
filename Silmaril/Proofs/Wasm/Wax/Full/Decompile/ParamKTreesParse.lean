module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLex.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreeExprParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundBodyParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLex
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: production parse of the generated `ktreesAst`-profile module

* `stmtSeq_body`: the body `c;` is a one-statement `StmtSeq` from statement fuel
  `16 * c.ksize + 18`. The expression is `KTreeExprParse.frun_expr_ktree` at level `0`
  (`kinds_one`: `pStmt` prints the same tokens). The statement head is `StmtListParse`'s literal
  or identifier case, and `kinds_stmt` rules out `=` and compound assignments after a head
  identifier.
* `frun_moduleField_kfn`: one function field at any index, width, tree and export name. The
  header is `BoundBodyParse.frun_moduleField_boundT`, at the field's own export bytes, function
  name and type name.
* `fields_loop_kfn` and `parseTokens_ktrees`: both type lines (`frun_moduleField_typeTreeT` at
  `t_0` and `t_1`), then the indexed loop at module-field fuel `64 * ts.size + 63`. That fuel
  covers every body because each tree's tokens are part of the input
  (`ksize_le_fieldsKinds`).
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse
open Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundBodyParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BodyModuleParse (relocInstrs_eq_map)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreeExprParse
  (kinds_head frun_expr_ktree ksize_pos)

variable {t : Silmaril.Wasm.IntType}

/-! ## The body statement `c;` -/

theorem kinds_one : ∀ c : KTree t, ktreeKinds Render.pStmt c = ktreeKinds 0 c
  | .param _ => rfl
  | .lit b => by
    cases t with
    | i32 => simp [ktreeKinds, leafKinds, leafParen, Render.pStmt]
    | i64 => rfl
  | .bin o a b => by
    have h1 : ¬ binLvl o < Render.pStmt := by cases o <;> simp [binLvl, Render.pStmt]
    simp [ktreeKinds, h1]
  | .call j a b => by simp [ktreeKinds, Render.pPostfix, Render.pStmt]

theorem leaf_stmt (q : Nat) (b : BitVec t.width) : (leafKinds t q b).all stmtSafe = true := by
  cases t with
  | i32 => simp only [leafKinds, signedKinds]; split <;> split <;> simp [stmtSafe, compoundOp?]
  | i64 => simp only [leafKinds, signedKinds]; split <;> simp [stmtSafe, compoundOp?]

theorem recv_stmt (b : BitVec t.width) : (recvKinds t b).all stmtSafe = true := by
  cases t with
  | i32 => simp only [recvKinds, signedKinds]; split <;> simp [stmtSafe, compoundOp?]
  | i64 => exact leaf_stmt Render.pPostfix b

theorem safe_lparen : stmtSafe .lparen = true := rfl
theorem safe_rparen : stmtSafe .rparen = true := rfl
theorem safe_dot : stmtSafe .dot = true := rfl
theorem safe_comma : stmtSafe .comma = true := rfl
theorem safe_ident (x : String) : stmtSafe (.ident x) = true := rfl
theorem safe_binTok (o : Silmaril.Wasm.IntBinOp) : stmtSafe (binTok o) = true := by
  cases o <;> (try rename_i s; cases s) <;> rfl

/-- No token of a printed tree is `=` or a compound assignment. -/
theorem kinds_stmt : ∀ (p : Nat) (c : KTree t), (ktreeKinds p c).all stmtSafe = true
  | _, .param _ => rfl
  | p, .lit b => leaf_stmt p b
  | p, .bin o a b => by
    have hrecv : (match a.lit? with
        | some c => recvKinds t c
        | none => ktreeKinds Render.pPostfix a).all stmtSafe = true := by
      split
      · exact recv_stmt _
      · exact kinds_stmt _ a
    simp only [ktreeKinds]
    split <;> split <;>
      simp only [List.all_append, List.all_cons, List.all_nil, kinds_stmt _ a,
        kinds_stmt _ b, safe_lparen, safe_rparen, safe_dot, safe_ident, safe_binTok,
        Bool.and_true] <;>
      exact hrecv
  | p, .call j a b => by
    simp only [ktreeKinds]
    split <;>
      simp only [List.all_append, List.all_cons, List.all_nil, kinds_stmt _ a,
        kinds_stmt _ b, safe_lparen, safe_rparen, safe_comma, safe_ident, Bool.and_true]

theorem safe_of {u : Token} (h : stmtSafe u = true) : u ≠ .equal ∧ compoundOp? u = none := by
  simp only [stmtSafe, Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none] at h
  exact h

/-- **The body statement** `c;` at cursor `b`, before `}`: a one-statement `StmtSeq` at every
statement fuel from `16 * c.ksize + 18`. -/
theorem stmtSeq_body {ts : Array LToken} (c : KTree t) (m b : Nat) (r : List Token)
    (h : (KL ts).drop b = ktreeKinds Render.pStmt c ++ .semi :: .rbrace :: r) :
    ∃ x, StmtSeq ts (m + 16 * c.ksize + 18) b [x]
        (b + (ktreeKinds Render.pStmt c).length + 1) ∧ relocInstr Loc.dummy x = c.wax := by
  rw [kinds_one] at h ⊢
  obtain ⟨x, k, he, hw, hk⟩ :=
    frun_expr_ktree c.ksize c (le_refl _) m 0 .semi (.rbrace :: r) b (by omega) h
      (Or.inl (by simp))
  have hq : (KL ts).drop (b + (ktreeKinds 0 c).length) = .semi :: .rbrace :: r := fdrop_add h
  obtain ⟨t0, r0, h0, hh⟩ := kinds_head 0 c
  have hpos : b < b + (ktreeKinds 0 c).length := by simp [h0]
  have hd : (KL ts).drop b = t0 :: (r0 ++ .semi :: .rbrace :: r) := by rw [h, h0]; rfl
  have hnil : StmtSeq ts (m + 16 * c.ksize + 16 + 2) (b + (ktreeKinds 0 c).length + 1) []
      (b + (ktreeKinds 0 c).length + 1) := stmtSeq_nil
  refine ⟨x, ?_, hw⟩
  rw [show m + 16 * c.ksize + 18 = m + 16 * c.ksize + 16 + 2 by omega]
  rcases hh with rfl | rfl | ⟨_, rfl⟩ | ⟨y, rfl⟩
  · exact stmtSeq_cons_lit hd (Or.inr (Or.inl rfl)) he hk hpos hq hnil
  · exact stmtSeq_cons_lit hd (Or.inl rfl) he hk hpos hq hnil
  · exact stmtSeq_cons_lit hd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))) he hk hpos
      hq hnil
  · obtain ⟨u, r1, h1, hu⟩ : ∃ u r1, r0 ++ .semi :: .rbrace :: r = u :: r1 ∧
        stmtSafe u = true := by
      cases r0 with
      | nil => exact ⟨_, _, rfl, rfl⟩
      | cons z zs =>
        refine ⟨z, _, rfl, ?_⟩
        have := kinds_stmt 0 c
        rw [h0] at this
        simp only [List.all_cons, Bool.and_eq_true] at this
        exact this.2.1
    rw [h1] at hd
    exact stmtSeq_cons_ident hd (safe_of hu).1 (safe_of hu).2 he hk hpos (by rw [hq]) hnil

/-! ## One function field -/

theorem localName_zero : Convert.localName 0 = "x_0" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

theorem localName_one : Convert.localName 1 = "x_1" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

theorem kfieldKinds_eq (j : Nat) (c : KTree t) (name : String) :
    kfieldKinds j ⟨t, c⟩ name = attrKinds name.toUTF8.toList ++ .fn ::
      .ident (Convert.funcName j) :: (hdTailT (Convert.typeName (tyNum t)) (sty t) ++ .lbrace ::
        (ktreeKinds Render.pStmt c ++ [.semi, .rbrace])) := by
  simp [kfieldKinds, attrKinds, hdTailT, paramsToks, twoParams, SParam.toks, resToks, sty_name,
    localName_zero, localName_one]

theorem kfieldKinds_length (j : Nat) (c : KTree t) (name : String) :
    (kfieldKinds j ⟨t, c⟩ name).length = 22 + (ktreeKinds Render.pStmt c).length + 2 := by
  rw [kfieldKinds_eq]
  simp [attrKinds, hdTailT, paramsToks, twoParams, SParam.toks, resToks]
  omega

/-- **One function field**, at any index `j`, either width, any tree and any export name, from
any cursor `i`, before any suffix, at module-field fuel `k + 16 * c.ksize + 21` for every `k`. -/
theorem frun_moduleField_kfn {ts : Array LToken} {i k j : Nat} {name : String} {c : KTree t}
    {r : List Token} (h : (KL ts).drop i = kfieldKinds j ⟨t, c⟩ name ++ r) :
    ∃ lf, frun (moduleField ts (k + 16 * c.ksize + 21)) i =
        .ok (.plain lf, i + (kfieldKinds j ⟨t, c⟩ name).length) ∧
      relocLocatedField Loc.dummy lf = ktreeFnField j ⟨t, c⟩ name := by
  rw [kfieldKinds_eq] at h
  have h' : (KL ts).drop i = attrKinds name.toUTF8.toList ++ .fn ::
      .ident (Convert.funcName j) :: (hdTailT (Convert.typeName (tyNum t)) (sty t) ++ .lbrace ::
        (ktreeKinds Render.pStmt c ++ .semi :: .rbrace :: r)) := by rw [h]; simp
  have hb : (KL ts).drop (i + 22) = ktreeKinds Render.pStmt c ++ .semi :: .rbrace :: r := by
    have := fdrop_add (l := attrKinds name.toUTF8.toList ++ .fn ::
      .ident (Convert.funcName j) :: (hdTailT (Convert.typeName (tyNum t)) (sty t) ++ [.lbrace]))
      (r := ktreeKinds Render.pStmt c ++ .semi :: .rbrace :: r) (by rw [h']; simp)
    simpa [attrKinds, hdTailT, paramsToks, twoParams, SParam.toks, resToks] using this
  obtain ⟨x, hs, hw⟩ := stmtSeq_body c k (i + 22) r hb
  have hr : (KL ts).drop (i + 22 + (ktreeKinds Render.pStmt c).length + 1) = .rbrace :: r :=
    fdrop_succ (fdrop_add hb)
  obtain ⟨lf, hmf, l₁, l₂, l₃, l₄, ft, sp, rfl, hp, hrr⟩ :=
    frun_moduleField_boundT (n := k + 16 * c.ksize + 16) h'
      (by rw [show k + 16 * c.ksize + 16 + 2 = k + 16 * c.ksize + 18 by omega]; exact hs) hr
  rw [show k + 16 * c.ksize + 16 + 5 = k + 16 * c.ksize + 21 by omega,
    show i + 22 + (ktreeKinds Render.pStmt c).length + 1 + 1 =
      i + (kfieldKinds j ⟨t, c⟩ name).length by rw [kfieldKinds_length]; omega] at hmf
  refine ⟨_, hmf, ?_⟩
  · simp only [relocLocatedField, relocField, Option.map_some, reloc_ft hp hrr]
    simp only [relocInstrs_eq_map, List.map_cons, List.map_nil, hw, ktreeFnField, sty_full]
    rfl

/-! ## The indexed module loop -/

theorem leaf_ne (q : Nat) (b : BitVec t.width) : 1 ≤ (leafKinds t q b).length := by
  cases t with
  | i32 => simp only [leafKinds, signedKinds]; split <;> simp
  | i64 => simp [leafKinds]

theorem ksize_le_kinds : ∀ (p : Nat) (c : KTree t), c.ksize ≤ (ktreeKinds p c).length
  | _, .param _ => by simp [KTree.ksize, ktreeKinds]
  | p, .lit b => by simpa [KTree.ksize, ktreeKinds] using leaf_ne p b
  | p, .bin o a b => by
    have := ksize_le_kinds (binLvl o) a
    have := ksize_le_kinds (binLvl o + 1) b
    have := ksize_le_kinds Render.pAssign b
    cases ha : a.lit? with
    | some cc =>
      have hr : 1 ≤ (recvKinds t cc).length := by
        cases t with
        | i32 => simp [recvKinds]
        | i64 => simpa [recvKinds] using leaf_ne (t := .i64) Render.pPostfix cc
      have h1 : a.ksize = 1 := by rw [KTreeExprParse.lit?_some ha]; rfl
      simp only [ktreeKinds, KTree.ksize, ha]
      split <;> split <;> simp <;> omega
    | none =>
      have := ksize_le_kinds Render.pPostfix a
      simp only [ktreeKinds, KTree.ksize, ha]
      split <;> split <;> simp <;> omega
  | p, .call j a b => by
    have := ksize_le_kinds Render.pAssign a
    have := ksize_le_kinds Render.pAssign b
    simp only [ktreeKinds, KTree.ksize]
    split <;> simp <;> omega

/-- The kinds of the indexed fields `L`. -/
def fieldsKinds (L : List ((String × KFn) × Nat)) : List Token :=
  L.flatMap fun (p, j) => kfieldKinds j p.2 p.1

/-- **The module loop**, over any list `L` of indexed fields, at any module-field fuel `K` that
covers every body. -/
theorem fields_loop_kfn {ts : Array LToken} {K : Nat} :
    ∀ (L : List ((String × KFn) × Nat)) (acc : Array RawField) (i : Nat) (Ls : List Nat),
    (KL ts).drop i = fieldsKinds L ++ [.eof] → L.length < Ls.length →
    (∀ e ∈ L, 16 * e.1.2.2.ksize + 21 ≤ K) →
    ∃ acc' i', frun (forIn Ls acc (flBody ts K)) i = .ok (acc', i') ∧
      (KL ts).drop i' = [.eof] ∧ ∃ lfs : List (Located (ModuleField Loc)),
        acc'.toList = acc.toList ++ lfs.map RawField.plain ∧
        lfs.map (relocLocatedField Loc.dummy) = L.map fun (p, j) => ktreeFnField j p.2 p.1
  | [], acc, i, a :: Ls, h, _, _ => by
    simp only [fieldsKinds, List.flatMap_nil, List.nil_append] at h
    refine ⟨acc, i, ?_, h, [], by simp, rfl⟩
    rw [frun_forIn_cons]
    simp [flBody, frun_bind, frun_peek h, startsField?, frun_pure]
  | ((name, ⟨t, c⟩), j) :: L, acc, i, a :: Ls, h, hl, hK => by
    have h' : (KL ts).drop i = kfieldKinds j ⟨t, c⟩ name ++ (fieldsKinds L ++ [.eof]) := by
      simp [fieldsKinds, h]
    have h0 : (KL ts).drop i = .sharp :: ((kfieldKinds j ⟨t, c⟩ name).tail ++
        (fieldsKinds L ++ [.eof])) := by rw [h']; rfl
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 16 * c.ksize + 21 :=
      ⟨K - (16 * c.ksize + 21), by have := hK _ (List.mem_cons_self ..); simp at this; omega⟩
    obtain ⟨lf, hmf, hv⟩ := frun_moduleField_kfn (k := k) h'
    obtain ⟨acc', i', hrec, hi', lfs, hacc, hall⟩ := fields_loop_kfn L (acc.push (.plain lf))
      (i + (kfieldKinds j ⟨t, c⟩ name).length) Ls (fdrop_add h') (by simp at hl ⊢; omega)
      (fun e he => hK e (List.mem_cons_of_mem _ he))
    refine ⟨acc', i', ?_, hi', lf :: lfs, by rw [hacc]; simp, by simp [hv, hall]⟩
    rw [frun_forIn_cons]
    simp only [flBody, frun_bind, frun_peek h0, show (Token.sharp == Token.semi) = false by decide,
      Bool.false_eq_true, ↓reduceIte, show startsField? Token.sharp = true by decide, hmf,
      frun_pure, hrec]

/-! ## The module -/

theorem fieldsKinds_cons (e : (String × KFn) × Nat) (L : List ((String × KFn) × Nat)) :
    fieldsKinds (e :: L) = kfieldKinds e.2 e.1.2 e.1.1 ++ fieldsKinds L := by
  obtain ⟨⟨name, f⟩, j⟩ := e; rfl

theorem length_le_fieldsKinds : ∀ L : List ((String × KFn) × Nat),
    L.length ≤ (fieldsKinds L).length
  | [] => by simp [fieldsKinds]
  | ((name, ⟨t, c⟩), j) :: L => by
    have := length_le_fieldsKinds L
    rw [fieldsKinds_cons, List.length_append]
    simp only [kfieldKinds_length, List.length_cons]
    omega

theorem ksize_le_fieldsKinds : ∀ (L : List ((String × KFn) × Nat)), ∀ e ∈ L,
    e.1.2.2.ksize ≤ (fieldsKinds L).length
  | [], _, he => by simp at he
  | ((name, ⟨t, c⟩), j) :: L, e, he => by
    rw [fieldsKinds_cons, List.length_append]
    rcases List.mem_cons.mp he with rfl | he
    · have := ksize_le_kinds Render.pStmt c
      simp only [kfieldKinds_length]
      omega
    · have := ksize_le_fieldsKinds L e he
      omega

theorem ktypeKinds_eq (t : Silmaril.Wasm.IntType) :
    ktypeKinds t = [.type_, .ident (Convert.typeName (tyNum t)), .equal, .fn, .lparen,
      .ident (sty t).name, .comma, .ident (sty t).name, .rparen, .arrow, .ident (sty t).name,
      .semi] := by
  simp [ktypeKinds, sty_name]

/-- A parsed type line `type tn = fn(T, T) -> T;` relocates to `binTypeField t`. -/
theorem reloc_typeField (t : Silmaril.Wasm.IntType) (l₀ l₁ l₂ sp : Loc) :
    relocLocatedField Loc.dummy ⟨.type_ [⟨(⟨Convert.typeName (tyNum t), l₀⟩,
      funcSub ⟨[⟨(none, (sty t).full), l₁⟩, ⟨(none, (sty t).full), l₂⟩],
        [(sty t).full]⟩), sp⟩], sp⟩ = binTypeField t := by
  cases t <;> rfl

/-- **The module**: production `parseTokens` reads every token array of kinds `ktreesKinds fs`
as `ktreesAst fs`, up to locations. -/
theorem parseTokens_ktrees {ts : Array LToken} {fs : List (String × KFn)}
    (h : KL ts = ktreesKinds fs) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = ktreesAst fs := by
  have hK : ktreesKinds fs = ktypeKinds .i32 ++ (ktypeKinds .i64 ++
      (fieldsKinds fs.zipIdx ++ [.eof])) := by simp [ktreesKinds, fieldsKinds]
  rw [hK] at h
  have hsz : ts.size = 24 + (fieldsKinds fs.zipIdx).length + 1 := by
    have h1 := congrArg List.length h
    simp only [KL, List.length_map, Array.length_toList, List.length_append, ktypeKinds,
      List.length_cons, List.length_nil] at h1
    omega
  have hlen := length_le_fieldsKinds fs.zipIdx
  simp only [List.length_zipIdx] at hlen
  have h0 : (KL ts).drop 0 = ktypeKinds .i32 ++ (ktypeKinds .i64 ++
      (fieldsKinds fs.zipIdx ++ [.eof])) := by simp [h]
  have h0' : (KL ts).drop 0 = .type_ :: ((ktypeKinds .i32).tail ++ (ktypeKinds .i64 ++
      (fieldsKinds fs.zipIdx ++ [.eof]))) := by rw [h0]; rfl
  obtain ⟨TF1, htf1, hT1⟩ : ∃ TF, frun (moduleField ts (64 * ts.size + 62 + 1)) 0 =
      .ok (.plain TF, 0 + 12) ∧ relocLocatedField Loc.dummy TF = binTypeField .i32 := by
    obtain ⟨a₀, a₁, a₂, sa, htf⟩ := frun_moduleField_typeTreeT (k := 64 * ts.size + 62)
      (tn := Convert.typeName (tyNum .i32)) (T := sty .i32) (by rw [h0, ktypeKinds_eq])
    exact ⟨_, htf, reloc_typeField .i32 a₀ a₁ a₂ sa⟩
  have h12 : (KL ts).drop (0 + 12) = ktypeKinds .i64 ++ (fieldsKinds fs.zipIdx ++ [.eof]) :=
    fdrop_add (l := ktypeKinds .i32) h0
  have h12' : (KL ts).drop (0 + 12) = .type_ :: ((ktypeKinds .i64).tail ++
      (fieldsKinds fs.zipIdx ++ [.eof])) := by rw [h12]; rfl
  obtain ⟨TF2, htf2, hT2⟩ : ∃ TF, frun (moduleField ts (64 * ts.size + 62 + 1)) (0 + 12) =
      .ok (.plain TF, 0 + 12 + 12) ∧ relocLocatedField Loc.dummy TF = binTypeField .i64 := by
    obtain ⟨a₀, a₁, a₂, sa, htf⟩ := frun_moduleField_typeTreeT (k := 64 * ts.size + 62)
      (tn := Convert.typeName (tyNum .i64)) (T := sty .i64) (by rw [h12, ktypeKinds_eq])
    exact ⟨_, htf, reloc_typeField .i64 a₀ a₁ a₂ sa⟩
  have h24 : (KL ts).drop (0 + 12 + 12) = fieldsKinds fs.zipIdx ++ [.eof] :=
    fdrop_add (l := ktypeKinds .i64) h12
  obtain ⟨M, hM⟩ : ∃ M, ts.size = M + 1 + 1 := ⟨ts.size - 2, by omega⟩
  obtain ⟨acc', i', hloop, hi', lfs, hacc, hall⟩ :=
    fields_loop_kfn (ts := ts) (K := 64 * ts.size + 62 + 1) fs.zipIdx
      (#[RawField.plain TF1, RawField.plain TF2]) (0 + 12 + 12) (List.range' 2 (M + 1)) h24
      (by simp; omega)
      (fun e he => by have := ksize_le_fieldsKinds _ e he; omega)
  obtain ⟨_, he⟩ := frun_expect (w := "a module field or the end of the file") hi'
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  have hfl64 : 64 * (ts.size + 1) = 64 * ts.size + 62 + 1 + 1 := by omega
  refine ⟨TF1 :: TF2 :: lfs, ?_, ?_⟩
  · have hrun : frun (parseModule ts) 0 = .ok (TF1 :: TF2 :: lfs, i' + 1) := by
      simp only [parseModule, frun_bind, hfl64, fieldList_eq,
        Std.Legacy.Range.forIn_eq_forIn_range', hrs]
      rw [show ts.size + 1 = M + 1 + 1 + 1 by omega, List.range'_succ, List.range'_succ]
      simp only [frun_forIn_cons, flBody, frun_bind, frun_peek h0',
        show (Token.type_ == Token.semi) = false by decide, Bool.false_eq_true, ↓reduceIte,
        show startsField? Token.type_ = true by decide, htf1, frun_pure, frun_peek h12', htf2]
      have hpush : ((#[] : Array RawField).push (RawField.plain TF1)).push (RawField.plain TF2) =
          #[RawField.plain TF1, RawField.plain TF2] := rfl
      rw [hpush, show 0 + 1 + 1 = 2 from rfl]
      rw [show 64 * ts.size + 62 + 1 = 64 * ts.size + 63 by omega] at hloop
      have hl : lowerFields acc'.toList = .ok (TF1 :: TF2 :: lfs) := by
        have := lowerFields_go_plain (TF1 :: TF2 :: lfs) []
        rw [hacc]
        simpa [lowerFields] using this
      simp only [hloop, liftE, hl, frun_pure, he]
    show (parseModule ts).run' 0 = _
    have : (parseModule ts).run' 0 = (frun (parseModule ts) 0).map Prod.fst := rfl
    rw [this, hrun]; rfl
  · have hm : ∀ l : List (Located (ModuleField Loc)),
        relocLocatedFields Loc.dummy l = l.map (relocLocatedField Loc.dummy) := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih => simp [relocLocatedFields, ih]
    simp only [relocModule, hm, List.map_cons, hT1, hT2, hall, ktreesAst]

theorem parseTokens_ktrees_sameUpToLoc {ts : Array LToken} {fs : List (String × KFn)}
    (h : ts.toList.map (·.tok) = ktreesKinds fs) :
    ∃ p, parseTokens ts = .ok p ∧ SameUpToLoc p (ktreesAst fs) := by
  obtain ⟨p, hp, hr⟩ := parseTokens_ktrees h
  exact ⟨p, hp, (sameUpToLoc_iff Loc.dummy).mpr (by rw [← hr, relocModule_relocModule])⟩

/-- **Lex, then parse**: production `parseString` of the module text. -/
theorem parseString_ktreesText (fs : List (String × KFn)) :
    ∃ p, parseString (ktreesText fs) = .ok p ∧ SameUpToLoc p (ktreesAst fs) := by
  obtain ⟨ts, hlex, hk⟩ := KTreesLex.lex_ktreesText fs
  obtain ⟨p, hp, hs⟩ := parseTokens_ktrees_sameUpToLoc hk
  exact ⟨p, by rw [parseString, parseBytes, hlex]; exact hp, hs⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesParse
