module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GenCallParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamArgListParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExprLoopBase
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule

@[expose] public section

/-! # Proofs: production `expr` reads nested generated calls -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GenCallParse

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.GenCallParse

/-! ## Sizes and shapes -/

theorem gcSize_pos : ∀ g : GenCall, 1 ≤ gcSize g
  | .var _ => by simp [gcSize]
  | .call _ _ => by simp [gcSize]

theorem mem_size_le : ∀ (as : List GenCall), ∀ b ∈ as, gcSize b ≤ gcArgsSize as
  | [], _, hb => by simp at hb
  | a :: r, b, hb => by
    have ih := mem_size_le r
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · simp [gcArgsSize]
    · have := ih b hb; simp [gcArgsSize]; omega

mutual
theorem size_le_kinds : ∀ g : GenCall, gcSize g ≤ g.kinds.length
  | .var _ => by simp [gcSize, GenCall.kinds]
  | .call _ args => by
    have := args_le_kinds args
    simp only [gcSize, GenCall.kinds, List.length_cons, List.length_append, List.length_nil]
    omega

theorem args_le_kinds : ∀ as : List GenCall, gcArgsSize as ≤ (GenCall.argsKinds as).length
  | [] => by simp [gcArgsSize, GenCall.argsKinds]
  | [a] => by
    have := size_le_kinds a
    simp only [gcArgsSize, GenCall.argsKinds]
    omega
  | a :: b :: r => by
    have h1 := size_le_kinds a
    have h2 := args_le_kinds (b :: r)
    simp only [gcArgsSize, GenCall.argsKinds, List.length_append, List.length_cons] at h2 ⊢
    omega
end

theorem kinds_shape : ∀ g : GenCall, ∃ x rest, g.kinds = .ident x :: rest ∧
    (rest = [] ∨ ∃ rr, rest = .lparen :: rr)
  | .var _ => ⟨_, [], rfl, .inl rfl⟩
  | .call _ _ => ⟨_, _, rfl, .inr ⟨_, rfl⟩⟩

theorem identEnd_of_stops {u : Token} (hu : Stops 0 u) : ExprLoop.IdentEnd u := by
  rcases hu with h | ⟨q, b, _, hq⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp, by simp⟩
  · omega

theorem plainArgHead_of {ts : Array LToken} {i : Nat} {g : GenCall} {u : Token}
    {r : List Token} (h : (KL ts).drop i = g.kinds ++ u :: r) (hu : u ≠ .colon) :
    PlainArgHead ts i := by
  obtain ⟨x, rest, hk, hr⟩ := kinds_shape g
  rcases hr with rfl | ⟨rr, rfl⟩
  · exact ⟨.ident x, u, r, by rw [h, hk]; rfl, by simp, hu⟩
  · exact ⟨.ident x, .lparen, rr ++ u :: r, by rw [h, hk]; simp, by simp, by simp⟩

/-! ## The expression claim -/

/-- One argument, read by `expr` at fuel `N` before any level-zero stop. -/
def ArgOk (ts : Array LToken) (N : Nat) (b : GenCall) : Prop :=
  ∀ (i : Nat) (u : Token) (r : List Token), (KL ts).drop i = b.kinds ++ u :: r → Stops 0 u →
    ∃ x k, frun (expr ts N 0 false) i = .ok ((x, k), i + b.kinds.length) ∧
      relocInstr Loc.dummy x = b.wax

/-- **A non-empty argument list** before `)` is an `ArgSeq`. -/
theorem argSeq_gen {ts : Array LToken} {N : Nat} :
    ∀ (a : GenCall) (as : List GenCall) (i : Nat) (r : List Token),
      (∀ b ∈ a :: as, ArgOk ts N b) →
      (KL ts).drop i = GenCall.argsKinds (a :: as) ++ .rparen :: r →
      ∃ es, ArgSeq ts N i es (i + (GenCall.argsKinds (a :: as)).length) ∧
        es.map (relocInstr Loc.dummy) = GenCall.argsWax (a :: as)
  | a, [], i, r, hok, h => by
    have h' : (KL ts).drop i = a.kinds ++ .rparen :: r := by simpa [GenCall.argsKinds] using h
    obtain ⟨x, k, hx, hw⟩ := hok a (by simp) i .rparen r h' (Or.inl (by simp))
    have hpos : 0 < a.kinds.length := by
      have := size_le_kinds a; have := gcSize_pos a; omega
    have hlt : i < i + (GenCall.argsKinds [a]).length := by simp [GenCall.argsKinds]; omega
    have hx' : frun (expr ts N 0 false) i = .ok ((x, k), i + (GenCall.argsKinds [a]).length) := by
      simpa [GenCall.argsKinds] using hx
    have hd : (KL ts).drop (i + (GenCall.argsKinds [a]).length) = .rparen :: r := by
      simpa [GenCall.argsKinds] using fdrop_add h'
    have hseq : ArgSeq ts N i [x] (i + (GenCall.argsKinds [a]).length) :=
      ⟨plainArgHead_of h' (by simp), hlt, ⟨k, hx'⟩, ⟨r, hd⟩⟩
    exact ⟨[x], hseq, by simp [hw, GenCall.argsWax]⟩
  | a, b :: as, i, r, hok, h => by
    have h' : (KL ts).drop i = a.kinds ++ .comma :: (GenCall.argsKinds (b :: as) ++ .rparen :: r) :=
      by simpa [GenCall.argsKinds] using h
    obtain ⟨x, k, hx, hw⟩ := hok a (by simp) i .comma _ h' (Or.inl (by simp))
    have hq : (KL ts).drop (i + a.kinds.length) =
        .comma :: (GenCall.argsKinds (b :: as) ++ .rparen :: r) := fdrop_add h'
    obtain ⟨es, hs, hes⟩ := argSeq_gen b as (i + a.kinds.length + 1) r
      (fun c hc => hok c (by simp_all)) (fdrop_succ hq)
    have hpos : 0 < a.kinds.length := by
      have := size_le_kinds a; have := gcSize_pos a; omega
    obtain ⟨e', es', rfl⟩ : ∃ e' es', es = e' :: es' := by
      cases es with
      | nil => exact hs.elim
      | cons e' es' => exact ⟨e', es', rfl⟩
    refine ⟨x :: e' :: es', ⟨plainArgHead_of h' (by simp), i + a.kinds.length, by omega,
      ⟨k, hx⟩, ⟨_, hq⟩, ?_⟩, ?_⟩
    · have e : i + (GenCall.argsKinds (a :: b :: as)).length =
          i + a.kinds.length + 1 + (GenCall.argsKinds (b :: as)).length := by
        simp [GenCall.argsKinds]; omega
      rw [e]; exact hs
    · simp only [List.map_cons] at hes ⊢
      rw [hes, hw]; rfl

/-- The expression claim at size bound `m`. -/
def GClaim (ts : Array LToken) (m : Nat) : Prop :=
  ∀ g : GenCall, gcSize g ≤ m → ∀ (n i : Nat) (u : Token) (r : List Token),
    (KL ts).drop i = g.kinds ++ u :: r → Stops 0 u →
    ∃ x k, frun (expr ts (n + 8 * m) 0 false) i = .ok ((x, k), i + g.kinds.length) ∧
      relocInstr Loc.dummy x = g.wax ∧ (k = .plain ∨ k = .call)

/-- **Nested generated calls**, by strong induction on size. -/
theorem gclaim {ts : Array LToken} : ∀ m, GClaim ts m
  | 0 => fun g hs => absurd (gcSize_pos g) (by omega)
  | m + 1 => by
    intro g hs n i u r h hu
    have IH := gclaim (ts := ts) m
    cases g with
    | var k =>
      have h' : (KL ts).drop i = .ident (Convert.localName k) :: u :: r := by
        simpa [GenCall.kinds] using h
      obtain ⟨l, hx⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.ArgListParse.frun_expr_ident
        (m := n + 8 * m + 6) (mp := 0) h' (identEnd_of_stops hu) hu
      refine ⟨mkI (.get ⟨Convert.localName k, l⟩) l, .plain, ?_, ?_, Or.inl rfl⟩
      · rw [show n + 8 * (m + 1) = n + 8 * m + 6 + 2 by omega, hx]
        simp [GenCall.kinds]
      · simp [GenCall.wax, mkI, Convert.mk, Instr.noLoc, Instr.ofDesc, relocInstr, relocDesc,
          relocHints, Convert.ident, relocIdent]
        rfl
    | call j args =>
      cases args with
      | nil =>
        have h' : (KL ts).drop i = .ident (Convert.funcName j) :: .lparen :: .rparen :: u :: r := by
          simpa [GenCall.kinds, GenCall.argsKinds] using h
        obtain ⟨e, he, hr⟩ := ArgListParse.expr_call_nil (m := n + 8 * m + 5) (mp := 0) h' hu
        refine ⟨e, .call, ?_, ?_, Or.inr rfl⟩
        · rw [show n + 8 * (m + 1) = n + 8 * m + 5 + 3 by omega, he]
          simp [GenCall.kinds, GenCall.argsKinds]
        · rw [hr]; simp [GenCall.wax, GenCall.argsWax]
      | cons a as =>
        have hsz : ∀ b ∈ a :: as, gcSize b ≤ m := by
          intro b hb
          have := mem_size_le (a :: as) b hb
          simp only [gcSize] at hs
          omega
        have h0 : (KL ts).drop i = .ident (Convert.funcName j) :: .lparen ::
            (GenCall.argsKinds (a :: as) ++ .rparen :: u :: r) := by
          simpa [GenCall.kinds] using h
        have hok : ∀ b ∈ a :: as, ArgOk ts (n + 5 + 8 * m) b := by
          intro b hb i' u' r' hb' hu'
          obtain ⟨x, k, hx, hw, -⟩ := IH b (hsz b hb) (n + 5) i' u' r' hb' hu'
          exact ⟨x, k, hx, hw⟩
        obtain ⟨es, hsq, hes⟩ := argSeq_gen a as (i + 2) (u :: r) hok (fdrop_succ (fdrop_succ h0))
        have ha := ArgListParse.argList_seq hsq
        have hj : (KL ts).drop (i + 2 + (GenCall.argsKinds (a :: as)).length + 1) = u :: r := by
          have := fdrop_add (l := GenCall.argsKinds (a :: as) ++ [.rparen]) (r := u :: r)
            (by rw [fdrop_succ (fdrop_succ h0)]; simp)
          simpa [Nat.add_assoc] using this
        obtain ⟨l, l', hx⟩ := ArgListParse.expr_call (mp := 0) h0 ha hj hu
        refine ⟨mkI (.call (mkI (.get ⟨Convert.funcName j, l⟩) l) es) l', .call, ?_, ?_,
          Or.inr rfl⟩
        · rw [show n + 8 * (m + 1) = n + 5 + 8 * m + 1 + 2 by omega, hx]
          congr 2
          simp [GenCall.kinds]; omega
        · simp only [relocInstr, relocDesc, mkI, Convert.mk, Instr.ofDesc, relocHints,
            Proofs.Wasm.Wax.Full.Decompile.Param.ArgListParse.relocInstrs_eq_map, hes, GenCall.wax]
          rfl

/-- **The expression cursor**, at fuel `n + 8 * gcSize g`. -/
theorem frun_expr_gen {ts : Array LToken} (g : GenCall) (n i : Nat) (u : Token) (r : List Token)
    (h : (KL ts).drop i = g.kinds ++ u :: r) (hu : Stops 0 u) :
    ∃ x k, frun (expr ts (n + 8 * gcSize g) 0 false) i = .ok ((x, k), i + g.kinds.length) ∧
      relocInstr Loc.dummy x = g.wax ∧ (k = .plain ∨ k = .call) :=
  gclaim (gcSize g) g (le_refl _) n i u r h hu

/-! ## The statement contract -/

theorem stmts_c (g : GenCall) :
    Render.stmts 1 [(cStmt g).wax] = .ok ("    " ++ String.ofList (cStmt g).text ++ ";\n") := by
  have hsb : Render.startsWithBlock g.wax = false := by
    cases g <;> simp [GenCall.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.startsWithBlock,
      Render.isBlockLike]
  simp only [cStmt, Render.stmts,
    Proofs.Wasm.Wax.Full.LexInt.Call.render_gen 1 g Render.pStmt (by decide), hsb, bind,
    Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
  apply String.ext
  simp [Render.indent, String.toList_append]

theorem stmtLex_c (g : GenCall) : StmtLex (cStmt g).lex := by
  obtain ⟨r, hr⟩ := Proofs.Wasm.Wax.Full.LexInt.Call.text_head g
  refine ⟨?_, Proofs.Wasm.Wax.Full.LexInt.CallModule.text_ascii g, ?_⟩
  · rcases hr with hr | hr
    · exact ⟨'x', r, by simp [cStmt, BodyStmt.lex, hr], by decide, by decide⟩
    · exact ⟨'f', r, by simp [cStmt, BodyStmt.lex, hr], by decide, by decide⟩
  · intro src pre post h
    exact Proofs.Wasm.Wax.Full.LexInt.Call.seg_gen g h (Or.inr (Or.inr (Or.inr rfl)))

theorem stmtCursor_c (g : GenCall) : StmtCursor (cStmt g) := by
  intro ts n j k r es bs hn h htail
  simp only [cStmt] at hn h htail ⊢
  obtain ⟨x, kk, hx, hw, hk⟩ := frun_expr_gen g (n - 2 - 8 * gcSize g) j .semi r h
    (Or.inl (by simp))
  rw [show n - 2 - 8 * gcSize g + 8 * gcSize g = n - 2 by omega] at hx
  obtain ⟨x0, rest, hkd, hrest⟩ := kinds_shape g
  have hpos : 0 < g.kinds.length := by rw [hkd]; simp
  rcases hrest with rfl | ⟨rr, rfl⟩
  · have h2 : (KL ts).drop j = .ident x0 :: .semi :: r := by rw [h, hkd]; rfl
    have hst := StmtListParse.statement_ident h2 (by decide) (by decide) hx hk
    rw [show n - 2 + 2 = n by omega] at hst
    exact ⟨x, false, StmtBlockParse.BlkSeq.stmt h2 (StmtListParse.stmtHead_ident x0)
      (by omega) hst (fdrop_add h) htail, hw⟩
  · have h2 : (KL ts).drop j = .ident x0 :: .lparen :: (rr ++ .semi :: r) := by
      rw [h, hkd]; simp
    have hst := StmtListParse.statement_ident h2 (by decide) (by decide) hx hk
    rw [show n - 2 + 2 = n by omega] at hst
    exact ⟨x, false, StmtBlockParse.BlkSeq.stmt (r := .lparen :: (rr ++ .semi :: r)) h2
      (StmtListParse.stmtHead_ident x0) (by omega) hst (fdrop_add h) htail, hw⟩

/-- **Every generated call (or name)** satisfies the statement contract. -/
theorem stmtRT_c (g : GenCall) : StmtRT (cStmt g) := by
  refine ⟨stmts_c g, stmtLex_c g, ?_, stmtCursor_c g⟩
  have := size_le_kinds g
  simp only [cStmt]
  omega

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GenCallParse
