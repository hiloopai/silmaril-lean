module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundBodyParse
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: syntax-indexed bound bodies

* `frun_bstmt`: one supported statement, at any statement fuel from `s.fuel`.
* `bstmts_seq`: a list of them before `}` is a `StmtSeq` at any statement fuel from `bodyFuel`.
* `bodyFuel_le`: the compositional fuel bound `bodyFuel ss ≤ 16 * (bodyKinds t ss).length + 18`.
* `parseTokens_bstmts`: the two-parameter module with any supported body parses back, with no
  hypotheses beyond the token-shape equality.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BStmtParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse

/-- The first token of a tree is `(` or a parameter name. -/
theorem tree_head (e : OpTree) : ∃ u rest, e.kinds 0 = u :: rest ∧
    (u = .lparen ∨ ∃ k, u = .ident (Convert.localName k)) := by
  rcases kinds_head 0 e with h | ⟨k, h⟩ <;>
  · cases hk : e.kinds 0 with
    | nil => simp [hk] at h
    | cons u rest =>
      simp only [hk, List.head?_cons, Option.some.injEq] at h
      exact ⟨u, rest, rfl, by subst h; first | exact Or.inl rfl | exact Or.inr ⟨k, rfl⟩⟩

/-- What one statement contributes to a `StmtSeq`. -/
def StepOk (ts : Array LToken) (n i : Nat) (s : BStmt) (t : Silmaril.Wasm.IntType)
    (rest : List Token) : Prop :=
  ∃ tok r e q, (KL ts).drop i = tok :: r ∧ StmtHead tok ∧ i < q ∧
    frun (statement ts n) i = .ok (e, q) ∧ (KL ts).drop q = .semi :: rest ∧
    q + 1 = i + (s.kinds t).length ∧ relocInstr Loc.dummy e = s.wax t

theorem tree_stop {ts : Array LToken} {i : Nat} {e : OpTree} {rest : List Token}
    (h : (KL ts).drop i = e.kinds 0 ++ .semi :: rest) :
    (KL ts).drop (i + (e.kinds 0).length) = .semi :: rest := fdrop_add h

/-- **One supported statement**, at any statement fuel from `s.fuel`. -/
theorem frun_bstmt {ts : Array LToken} {t : Silmaril.Wasm.IntType} {n i : Nat} :
    ∀ (s : BStmt) (rest : List Token), (KL ts).drop i = s.kinds t ++ rest → s.fuel ≤ n →
      StepOk ts n i s t rest
  | .call (f, x, xs), rest, h, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by simp [BStmt.fuel] at hn; omega⟩
    have h' : (KL ts).drop i = .ident f :: .lparen ::
        (ArgListParse.identArgKinds (x :: xs) ++ .rparen :: .semi :: rest) := by
      simpa [BStmt.kinds, callStmtKinds] using h
    obtain ⟨e, he, hre⟩ := ArgListParse.expr_call_idents (m := m) (mp := 0) h' (Or.inl (by simp))
    have hq : (KL ts).drop (i + 2 + (ArgListParse.identArgKinds (x :: xs)).length + 1) =
        .semi :: rest := by
      have := fdrop_add (l := ArgListParse.identArgKinds (x :: xs) ++ [.rparen])
        (r := .semi :: rest) (by rw [fdrop_succ (fdrop_succ h')]; simp)
      simpa [Nat.add_assoc] using this
    exact ⟨_, _, e, _, h', stmtHead_ident f, by omega,
      statement_ident h' (by simp) rfl he (Or.inr rfl), hq,
      by simp [BStmt.kinds, callStmtKinds]; omega, by simp only [BStmt.wax, callWax]; exact hre⟩
  | .letTree x e, rest, h, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 * e.size + 17 :=
      ⟨n - (16 * e.size + 17), by simp [BStmt.fuel] at hn; omega⟩
    have h' : (KL ts).drop i = .let_ :: .ident x :: .colon :: .ident (sty t).name :: .equal ::
        (e.kinds 0 ++ .semi :: rest) := by
      rw [sty_name]; simpa [BStmt.kinds] using h
    have h5 : (KL ts).drop (i + 5) = e.kinds 0 ++ .semi :: rest := by
      have := fdrop_add (l := [.let_, .ident x, .colon, .ident (sty t).name, .equal])
        (r := e.kinds 0 ++ .semi :: rest) (by rw [h']; rfl)
      simpa using this
    obtain ⟨y, k, he, hw, _⟩ := frun_expr_tree e.size e (le_refl _) m 0 .semi _ (i + 5) h5
      (Or.inl (by simp))
    obtain ⟨l, l', hst⟩ := statement_let_typed (n := m + 16 * e.size + 16) h' he
    exact ⟨_, _, _, _, h', stmtHead_let, by omega, hst, tree_stop h5,
      by simp [BStmt.kinds]; omega, by simp only [BStmt.wax]; rw [← hw]; cases t <;> rfl⟩
  | .setTree x e, rest, h, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 * e.size + 17 :=
      ⟨n - (16 * e.size + 17), by simp [BStmt.fuel] at hn; omega⟩
    have h' : (KL ts).drop i = .ident x :: .equal :: (e.kinds 0 ++ .semi :: rest) := by
      simpa [BStmt.kinds] using h
    have h2 : (KL ts).drop (i + 2) = e.kinds 0 ++ .semi :: rest := fdrop_succ (fdrop_succ h')
    obtain ⟨y, k, he, hw, _⟩ := frun_expr_tree e.size e (le_refl _) m 0 .semi _ (i + 2) h2
      (Or.inl (by simp))
    obtain ⟨l, l', hst⟩ := statement_set (n := m + 16 * e.size + 16) h' he
    exact ⟨_, _, _, _, h', stmtHead_ident x, by omega, hst, tree_stop h2,
      by simp [BStmt.kinds]; omega, by simp only [BStmt.wax]; rw [← hw]; rfl⟩
  | .retTree e, rest, h, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 * e.size + 17 :=
      ⟨n - (16 * e.size + 17), by simp [BStmt.fuel] at hn; omega⟩
    have h' : (KL ts).drop i = .return_ :: (e.kinds 0 ++ .semi :: rest) := by
      simpa [BStmt.kinds] using h
    have h1 : (KL ts).drop (i + 1) = e.kinds 0 ++ .semi :: rest := fdrop_succ h'
    obtain ⟨u, rest', hk, hu⟩ := tree_head e
    have h'' : (KL ts).drop i = .return_ :: u :: (rest' ++ .semi :: rest) := by
      rw [h', hk]; rfl
    obtain ⟨y, k, he, hw, _⟩ := frun_expr_tree e.size e (le_refl _) m 0 .semi _ (i + 1) h1
      (Or.inl (by simp))
    have hsu : startsExpr u = true := by
      rcases hu with rfl | ⟨k, rfl⟩ <;> rfl
    obtain ⟨l, hst⟩ := statement_return (n := m + 16 * e.size + 16) h'' hsu he
    exact ⟨_, _, _, _, h', stmtHead_return, by omega, hst, tree_stop h1,
      by simp [BStmt.kinds]; omega, by simp only [BStmt.wax]; rw [← hw]; rfl⟩
  | .retName x, rest, h, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by simp [BStmt.fuel] at hn; omega⟩
    have h' : (KL ts).drop i = .return_ :: .ident x :: .semi :: rest := by
      simpa [BStmt.kinds] using h
    obtain ⟨lx, hx⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.ArgListParse.frun_expr_ident
      (m := m) (mp := 0) (fdrop_succ h') ⟨by simp, by simp, by simp⟩ (Or.inl (by simp))
    obtain ⟨l, hst⟩ := statement_return (n := m + 2) h' rfl hx
    exact ⟨_, _, _, _, h', stmtHead_return, by omega, hst, fdrop_succ (fdrop_succ h'),
      by simp [BStmt.kinds], rfl⟩
  | .tree e, rest, h, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 * e.size + 18 :=
      ⟨n - (16 * e.size + 18), by simp [BStmt.fuel] at hn; omega⟩
    have h' : (KL ts).drop i = e.kinds 0 ++ .semi :: rest := by simpa [BStmt.kinds] using h
    obtain ⟨y, hst, hw⟩ := frun_statement_tree (n := m) h'
    obtain ⟨u, rest', hk, hu⟩ := tree_head e
    have hd : (KL ts).drop i = u :: (rest' ++ .semi :: rest) := by rw [h', hk]; rfl
    have hsz := size_pos e
    have hlen : 0 < (e.kinds 0).length := by rw [hk]; simp
    refine ⟨u, _, y, _, hd, ?_, by omega, hst, tree_stop h', by simp [BStmt.kinds, Nat.add_assoc], hw⟩
    rcases hu with rfl | ⟨k, rfl⟩
    · exact ⟨by simp, by simp, rfl, rfl⟩
    · exact stmtHead_ident _

theorem bodyKinds_cons (t : Silmaril.Wasm.IntType) (s : BStmt) (ss : List BStmt) :
    bodyKinds t (s :: ss) = s.kinds t ++ bodyKinds t ss := by
  simp [bodyKinds]

/-- **A supported body** before `}` is a `StmtSeq` at any statement fuel from `bodyFuel ss`. -/
theorem bstmts_seq {ts : Array LToken} {t : Silmaril.Wasm.IntType} :
    ∀ (ss : List BStmt) (i n : Nat) (r : List Token),
      (KL ts).drop i = bodyKinds t ss ++ .rbrace :: r → bodyFuel ss ≤ n →
      ∃ es, StmtSeq ts n i es (i + (bodyKinds t ss).length) ∧
        es.map (relocInstr Loc.dummy) = ss.map (BStmt.wax t)
  | [], i, _, _, _, _ => ⟨[], by simp [bodyKinds, StmtSeq], rfl⟩
  | s :: ss, i, n, r, h, hn => by
    have hn' : s.fuel ≤ n ∧ bodyFuel ss ≤ n := by
      simp only [bodyFuel, List.foldr_cons] at hn ⊢; omega
    rw [bodyKinds_cons, List.append_assoc] at h
    obtain ⟨tok, r0, e, q, hd, hh, hiq, hst, hq, hql, hw⟩ := frun_bstmt s _ h hn'.1
    obtain ⟨es, hs, hes⟩ := bstmts_seq ss (q + 1) n r (fdrop_succ hq) hn'.2
    refine ⟨e :: es, ?_, by simp [hw, hes]⟩
    rw [bodyKinds_cons, List.length_append, ← Nat.add_assoc, ← hql]
    exact stmtSeq_cons hd hh hiq hst hq hs

/-- The fuel of one statement is bounded by its token count. -/
theorem fuel_le (t : Silmaril.Wasm.IntType) : ∀ s : BStmt, s.fuel ≤ 16 * (s.kinds t).length + 18
  | .call _ => by simp [BStmt.fuel]
  | .letTree _ e => by have := size_le_kinds 0 e; simp [BStmt.fuel, BStmt.kinds]; omega
  | .setTree _ e => by have := size_le_kinds 0 e; simp [BStmt.fuel, BStmt.kinds]; omega
  | .retTree e => by have := size_le_kinds 0 e; simp [BStmt.fuel, BStmt.kinds]; omega
  | .retName _ => by simp [BStmt.fuel]
  | .tree e => by have := size_le_kinds 0 e; simp [BStmt.fuel, BStmt.kinds]; omega

/-- **The compositional fuel bound** of a body. -/
theorem bodyFuel_le (t : Silmaril.Wasm.IntType) :
    ∀ ss : List BStmt, bodyFuel ss ≤ 16 * (bodyKinds t ss).length + 18
  | [] => by simp [bodyFuel]
  | s :: ss => by
    have h1 := fuel_le t s
    have h2 := bodyFuel_le t ss
    simp only [bodyFuel, List.foldr_cons] at h2 ⊢
    rw [bodyKinds_cons, List.length_append]
    omega

/-- **The two-parameter module with any supported body parses back**, with no hypotheses beyond
the token-shape equality. -/
theorem parseTokens_bstmts {ts : Array LToken} {t : Silmaril.Wasm.IntType} (ss : List BStmt)
    (h : ts.toList.map (·.tok) = boundModKinds t (bodyKinds t ss)) :
    ∃ p, parseTokens ts = .ok p ∧
      relocModule Loc.dummy p = boundModuleAst t (ss.map (BStmt.wax t)) := by
  have hb := bodyFuel_le t ss
  have hlen := congrArg List.length h
  simp only [List.length_map, Array.length_toList, boundModKinds, boundPrefixKinds,
    List.length_append, List.length_cons, List.length_nil] at hlen
  refine BoundBodyParse.parseTokens_boundBody (d := bodyFuel ss) (fun n hn => ?_) (by omega) h
  have h34 : (KL ts).drop 34 = bodyKinds t ss ++ .rbrace :: [.eof] := by
    have h' : KL ts = boundPrefixKinds t ++ (bodyKinds t ss ++ [.rbrace, .eof]) := by
      simpa [KL, boundModKinds] using h
    rw [h']
    simp [boundPrefixKinds]
  exact bstmts_seq ss 34 n _ h34 hn

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BStmtParse
